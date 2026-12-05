module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kim Klinger-Logan, Ksenia Fedosova,
   "Shifted convolution sums motivated by string theory", arXiv:2307.03144,
   https://arxiv.org/abs/2307.03144, DOI: https://doi.org/10.1016/j.jnt.2024.01.012. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_03144.DivisorUnfolding

/-!
# Polynomial-Weighted Shifted Convolution Sum (`arXiv:2307.03144`, Lemma 3.1 & Theorem 1.1)

This module formalizes Lemma 3.1 and Theorem 1.1 of Ksenia Fedosova and Kim Klinger-Logan,
*"Shifted convolution sums motivated by string theory"* (`arXiv:2307.03144`):

1. **Diophantine inner $c$-sum evaluation (Lemma 3.1)**: unconditional absolute summability and
   exact closed forms for $\sum_{c \in \mathbb{N}_+} c^{r_2} \mathcal{T}_n(c, d)$ with polynomial
   weight $k \mapsto k^P$ ($P \le -2$, $\mathrm{Re}(r_2) + P < -1$), separating the divisor case
   $d \mid n$ (via `LSeries.gcdEulerProduct`) and the non-divisor case $d \nmid n$ (via residue
   regrouping and `HurwitzZeta.complexHurwitzZeta`).
2. **Exact shifted convolution identity (Theorem 1.1, Eq. (1.4))**: absolute summability of the
   shifted convolution sum and of the off-divisor series over $d \nmid n$, together with the exact
   three-term evaluation for $n \ne 0$, $\mathrm{Re}(r_1) < -1$, $P \le -2$, and
   $\mathrm{Re}(r_2) + P < -1$.
3. **Meromorphic continuations, special values, and vanishing (Theorem 1.1)**: meromorphic
   continuations `polyTermOne`, `polyTermTwo`, `polyInnerSum` (using Footnote 1's exponential
   continuation $e^{\pi i P} + 1$) and their real-symmetric continuations `polyTermTwoCos`,
   `polyInnerSumCos` (using $\cos(\pi P) + 1$), agreement at integer $P$, holomorphy away from
   $r_1 = -1$, $P = -1$, and $r_2 + P = -1$, exact special values and vanishing on
   $r_2 \in 2\mathbb{Z}$, $r_2 + P \in \mathbb{N}_0$, removable-singularity analysis at
   $P = -1$, and the $P = 1$ evaluations `one_add_exp_two_pi_mul_I_one`,
   `one_add_exp_two_pi_mul_I_one_ne_zero`, and
   `one_add_exp_two_pi_mul_I_one_ne_two_mul_evenDelta` of $1 + e^{2\pi i P}$.

## Main declarations

- `Papers.«arxiv-2307.03144».summable_pnat_cpow_mul_diophantineSum_zpow`,
  `Papers.«arxiv-2307.03144».tsum_pnat_cpow_mul_diophantineSum_zpow_of_dvd`,
  `Papers.«arxiv-2307.03144».tsum_pnat_cpow_mul_diophantineSum_zpow_of_not_dvd`,
  `Papers.«arxiv-2307.03144».complexHurwitzZeta_natCast_div_eq_hurwitzZeta`
- `Papers.«arxiv-2307.03144».summable_shiftedConv_zpow`,
  `Papers.«arxiv-2307.03144».summable_polyOffDivisorTerm`,
  `Papers.«arxiv-2307.03144».shiftedConv_zpow_eq`,
  `Papers.«arxiv-2307.03144».shiftedConv_zpow_eq_ofReal`
- `Papers.«arxiv-2307.03144».polyTermOne`, `Papers.«arxiv-2307.03144».polyTermTwo`,
  `Papers.«arxiv-2307.03144».polyTermTwoCos`, `Papers.«arxiv-2307.03144».polyInnerSum`,
  `Papers.«arxiv-2307.03144».polyInnerSumCos`
- `Papers.«arxiv-2307.03144».polyTermTwo_of_add_eq_zero`,
  `Papers.«arxiv-2307.03144».polyTermTwo_of_add_pos`,
  `Papers.«arxiv-2307.03144».tendsto_polyTermTwoCos_of_add_pos`,
  `Papers.«arxiv-2307.03144».polyInnerSum_eq_zero`,
  `Papers.«arxiv-2307.03144».tendsto_polyInnerSumCos_eq_zero`
- `Papers.«arxiv-2307.03144».tendsto_polyTermTwo_one_two_neg_one`,
  `Papers.«arxiv-2307.03144».tendsto_polyInnerSum_one_two_two_neg_one`,
  `Papers.«arxiv-2307.03144».one_add_exp_two_pi_mul_I_one`,
  `Papers.«arxiv-2307.03144».one_add_exp_two_pi_mul_I_one_ne_zero`,
  `Papers.«arxiv-2307.03144».one_add_exp_two_pi_mul_I_one_ne_two_mul_evenDelta`

## Source correspondence

- `Draft3.tex` (`arXiv:2307.03144`), Section 3.1:
  - Lemma 3.1 (`\label{lemma:ldn_is_equal_to_something_poly}`,
    `\eqref{eq:sum_over_c_of_bc_polynomial}`):
    `summable_pnat_cpow_mul_diophantineSum_zpow`,
    `tsum_pnat_cpow_mul_diophantineSum_zpow_of_dvd`,
    `tsum_pnat_cpow_mul_diophantineSum_zpow_of_not_dvd`.
- `Draft3.tex` (`arXiv:2307.03144`), Section 1.1 & Section 3.1:
  - Theorem 1.1 (`\label{thm:final_exact_result}`, `\eqref{eq:target_sum1}`):
    `summable_shiftedConv_zpow`, `summable_polyOffDivisorTerm`, `shiftedConv_zpow_eq`,
    `shiftedConv_zpow_eq_ofReal`, `polyTermOne`, `polyTermTwo`, `polyTermTwoCos`, `polyInnerSum`,
    `polyInnerSumCos`, `polyTermTwo_of_add_eq_zero`, `polyTermTwo_of_add_pos`,
    `tendsto_polyTermTwoCos_of_add_pos`, `polyInnerSum_eq_zero`,
    `tendsto_polyInnerSumCos_eq_zero`.
-/

public section

namespace Papers.arxiv_2307_03144

open Complex Real Set Filter Finset ArithmeticFunction
open scoped Topology

/-! ### Private Algebraic, Series, and Limit Helpers -/

private lemma inv_neg_one_zpow (P : ℤ) : ((-1 : ℂ) ^ P)⁻¹ = (-1 : ℂ) ^ P := by
  rw [← inv_zpow, inv_neg, inv_one]

private lemma neg_one_zpow_add_one (P : ℤ) : (-1 : ℂ) ^ (P + 1) = -((-1 : ℂ) ^ P) := by
  rw [zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_one]; ring

private lemma neg_one_zpow_two_mul (k : ℤ) : (-1 : ℂ) ^ (2 * k) = 1 := by
  rw [zpow_mul, zpow_two]; norm_num

private lemma exp_pi_mul_I_mul_intCast (P : ℤ) :
    Complex.exp ((Real.pi : ℂ) * Complex.I * (P : ℂ)) = (-1 : ℂ) ^ P := by
  rw [mul_comm ((Real.pi : ℂ) * Complex.I) (P : ℂ), Complex.exp_int_mul, Complex.exp_pi_mul_I]

private lemma cos_pi_mul_intCast (P : ℤ) :
    Complex.cos ((Real.pi : ℂ) * (P : ℂ)) = (-1 : ℂ) ^ P := by
  rw [Complex.cos, show (Real.pi : ℂ) * (P : ℂ) * Complex.I =
      (Real.pi : ℂ) * Complex.I * (P : ℂ) by ring,
    show -((Real.pi : ℂ) * (P : ℂ)) * Complex.I =
      (Real.pi : ℂ) * Complex.I * ((-P : ℤ) : ℂ) by push_cast; ring,
    exp_pi_mul_I_mul_intCast P, exp_pi_mul_I_mul_intCast (-P), zpow_neg, inv_neg_one_zpow]
  ring

private lemma summable_pnat_rpow_of_lt_neg_one {α : ℝ} (hα : α < -1) :
    Summable (fun d : ℕ+ ↦ ((d : ℕ) : ℝ) ^ α) := by
  have h1 : Summable (fun n : ℕ ↦ (n : ℝ) ^ α) := by
    simpa [Real.rpow_neg (Nat.cast_nonneg _)] using
      (Real.summable_nat_rpow_inv.mpr (by linarith : 1 < -α))
  exact summable_pnat_iff_summable_nat.mpr h1

private lemma summable_pnat_cpow_of_re_lt_neg_one {s : ℂ} (hs : s.re < -1) :
    Summable (fun d : ℕ+ ↦ ((d : ℕ) : ℂ) ^ s) :=
  Summable.of_norm <| (summable_pnat_rpow_of_lt_neg_one hs).congr fun d ↦
    (Complex.norm_natCast_cpow_of_pos d.pos s).symm

private lemma tsum_pnat_cpow_eq_riemannZeta {s : ℂ} (hs : s.re < -1) :
    (∑' d : ℕ+, ((d : ℕ) : ℂ) ^ s) = riemannZeta (-s) := by
  have hre : 1 < (-s).re := by rw [Complex.neg_re]; linarith
  rw [tsum_pnat_eq_tsum_succ (f := fun k : ℕ ↦ (k : ℂ) ^ s),
    zeta_eq_tsum_one_div_nat_add_one_cpow hre]
  refine tsum_congr fun n ↦ ?_
  rw [one_div, ← Complex.cpow_neg, neg_neg, Nat.cast_add, Nat.cast_one]

private lemma tsum_int_zpow_eq_two_mul_evenDelta_mul_zeta {P : ℤ} (hP : P ≤ -2) :
    (∑' m : ℤ, (m : ℂ) ^ P) = 2 * evenDelta P * riemannZeta (-(P : ℂ)) := by
  have hre : (P : ℂ).re < -1 := by rw [Complex.intCast_re]; exact_mod_cast (by omega : P < -1)
  have hpnat : HasSum (fun d : ℕ+ ↦ ((d : ℕ) : ℂ) ^ (P : ℂ)) (riemannZeta (-(P : ℂ))) :=
    tsum_pnat_cpow_eq_riemannZeta hre ▸ (summable_pnat_cpow_of_re_lt_neg_one hre).hasSum
  have hsucc : HasSum (fun n : ℕ ↦ (((n + 1 : ℕ) : ℂ) ^ P)) (riemannZeta (-(P : ℂ))) :=
    (hasSum_pnat_iff_hasSum_succ (f := fun k : ℕ ↦ (k : ℂ) ^ (P : ℂ)).mp hpnat).congr_fun
      fun n ↦ (Complex.cpow_intCast _ P).symm
  have hnat : HasSum (fun n : ℕ ↦ ((n : ℤ) : ℂ) ^ P) (riemannZeta (-(P : ℂ))) := by
    have h0 : HasSum (fun n : ℕ ↦ (((n + 1 : ℕ) : ℤ) : ℂ) ^ P)
        (riemannZeta (-(P : ℂ)) - ∑ i ∈ Finset.range 1, ((i : ℤ) : ℂ) ^ P) := by
      rw [Finset.sum_range_one, Nat.cast_zero, Int.cast_zero, zero_zpow P (by omega), sub_zero]
      exact hsucc.congr_fun fun n ↦ by rw [Int.cast_natCast]
    exact (hasSum_nat_add_iff' 1).mp h0
  have hneg : HasSum (fun n : ℕ ↦ (((-((n : ℤ) + 1) : ℤ) : ℂ) ^ P))
      ((-1 : ℂ) ^ P * riemannZeta (-(P : ℂ))) := by
    refine (hsucc.mul_left ((-1 : ℂ) ^ P)).congr_fun fun n ↦ ?_
    rw [show ((-((n : ℤ) + 1) : ℤ) : ℂ) = (-1 : ℂ) * ((n + 1 : ℕ) : ℂ) by push_cast; ring,
      mul_zpow]
  rw [(HasSum.of_nat_of_neg_add_one hnat hneg).tsum_eq, ← one_add_mul,
    one_add_neg_one_zpow_eq_two_mul_evenDelta]

private lemma diophantineSum_zpow_of_gcd_dvd {n : ℤ} (hn : n ≠ 0) {c d : ℕ} (hc : 0 < c)
    (hd : 0 < d) (hgcd : (Nat.gcd c d : ℤ) ∣ n) {P : ℤ} (hP : P ≤ -2) :
    diophantineSum n c d (fun k ↦ (k : ℂ) ^ P) =
      (scaleV c d : ℂ) ^ P * (∑' m : ℤ, (((m : ℝ) + shiftU n c d : ℝ) : ℂ) ^ P) +
        (-1 : ℂ) ^ (P + 1) * (n : ℂ) ^ P * dvdDelta c n := by
  have hsum : Summable (fun m : ℤ ↦ ((((m : ℝ) + shiftU n c d) * scaleV c d : ℝ) : ℂ) ^ P) := by
    refine ((HurwitzZeta.summable_int_add_zpow_neg (s := -P) (by omega)
      ((shiftU n c d : ℝ) : ℂ)).mul_left ((scaleV c d : ℂ) ^ P)).congr fun m ↦ ?_
    rw [neg_neg, Complex.ofReal_mul, mul_zpow, mul_comm, Complex.ofReal_add,
      Complex.ofReal_intCast]
  have hbase := diophantineSum_comp_cast_eq hn hc hd hgcd (g := fun x : ℝ ↦ (x : ℂ) ^ P) hsum
  have hcast : (fun k : ℤ ↦ (((k : ℝ) : ℂ) ^ P)) = fun k : ℤ ↦ (k : ℂ) ^ P :=
    funext fun k ↦ by rw [Complex.ofReal_intCast]
  rw [hcast] at hbase
  have hpull : (∑' m : ℤ, ((((m : ℝ) + shiftU n c d) * scaleV c d : ℝ) : ℂ) ^ P) =
      (scaleV c d : ℂ) ^ P * ∑' m : ℤ, (((m : ℝ) + shiftU n c d : ℝ) : ℂ) ^ P := by
    rw [← tsum_mul_left]
    exact tsum_congr fun m ↦ by rw [Complex.ofReal_mul, mul_zpow, mul_comm]
  rw [hbase, hpull, Complex.ofReal_zero, zero_zpow P (by omega), mul_zero, sub_zero,
    Complex.ofReal_neg, Complex.ofReal_intCast, show -(n : ℂ) = (-1 : ℂ) * (n : ℂ) by ring,
    mul_zpow, neg_one_zpow_add_one]
  ring

private lemma scaleV_cast_zpow_eq_div_gcd (c : ℕ) {d : ℕ} (hd : 0 < d) (P : ℤ) :
    (scaleV c d : ℂ) ^ P = (c : ℂ) ^ P * ((d / Nat.gcd c d : ℕ) : ℂ) ^ P := by
  have hg_ne : (Nat.gcd c d : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.gcd_pos_of_pos_right c hd).ne'
  have hdiv : ((d / Nat.gcd c d : ℕ) : ℂ) = (d : ℂ) / (Nat.gcd c d : ℂ) :=
    Nat.cast_div (Nat.gcd_dvd_right c d) hg_ne
  rw [scaleV_def, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_natCast,
    Complex.ofReal_natCast, Complex.ofReal_natCast, hdiv, mul_div_assoc, mul_zpow]

private lemma summable_pnat_dvd_term {n : ℤ} (hn : n ≠ 0) (r₂ : ℂ) (P : ℤ) :
    Summable (fun c : ℕ+ ↦
      (-1 : ℂ) ^ (P + 1) * (n : ℂ) ^ P * (((c : ℕ) : ℂ) ^ r₂ * dvdDelta (c : ℕ) n)) := by
  refine ((summable_pnat_cpow_dvd hn r₂).mul_left ((-1 : ℂ) ^ (P + 1) * (n : ℂ) ^ P)).congr
    fun c ↦ ?_
  by_cases h : ((c : ℕ) : ℤ) ∣ n <;> simp [dvdDelta_def, h]

private lemma pnat_cpow_mul_diophantineSum_zpow_of_dvd_pt {n : ℤ} (hn : n ≠ 0) (r₂ : ℂ)
    {d : ℕ} (hd : 0 < d) (hdn : (d : ℤ) ∣ n) {P : ℤ} (hP : P ≤ -2) (c : ℕ+) :
    ((c : ℕ) : ℂ) ^ r₂ * diophantineSum n (c : ℕ) d (fun k ↦ (k : ℂ) ^ P) =
      (-1 : ℂ) ^ (P + 1) * (n : ℂ) ^ P * (((c : ℕ) : ℂ) ^ r₂ * dvdDelta (c : ℕ) n) +
        (2 * (d : ℂ) ^ P * evenDelta P * riemannZeta (-(P : ℂ))) *
          (((Nat.gcd (c : ℕ) d : ℕ) : ℂ) ^ (-(P : ℂ)) /
            ((c : ℕ) : ℂ) ^ (-r₂ + -(P : ℂ))) := by
  have hgcd : (Nat.gcd (c : ℕ) d : ℤ) ∣ n :=
    dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right (c : ℕ) d)) hdn
  rw [diophantineSum_zpow_of_gcd_dvd hn c.pos hd hgcd hP, shiftU_eq_zero_of_dvd hdn]
  have hts : (∑' m : ℤ, (((m : ℝ) + 0 : ℝ) : ℂ) ^ P) =
      2 * evenDelta P * riemannZeta (-(P : ℂ)) := by
    simpa [add_zero, Complex.ofReal_intCast] using
      tsum_int_zpow_eq_two_mul_evenDelta_mul_zeta hP
  rw [hts, scaleV_def, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_natCast,
    Complex.ofReal_natCast, Complex.ofReal_natCast, div_zpow, mul_zpow]
  have hc_ne : ((c : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr c.ne_zero
  have hcp : ((c : ℕ) : ℂ) ^ r₂ * ((c : ℕ) : ℂ) ^ P =
      (((c : ℕ) : ℂ) ^ (-r₂ + -(P : ℂ)))⁻¹ := by
    rw [← Complex.cpow_intCast, ← Complex.cpow_add _ _ hc_ne, ← Complex.cpow_neg]
    congr 1; ring
  have hgp : (((Nat.gcd (c : ℕ) d : ℕ) : ℂ) ^ P)⁻¹ =
      ((Nat.gcd (c : ℕ) d : ℕ) : ℂ) ^ (-(P : ℂ)) := by
    rw [Complex.cpow_neg, Complex.cpow_intCast]
  rw [mul_add, div_eq_mul_inv, div_eq_mul_inv, ← hgp]
  linear_combination ((d : ℂ) ^ P * (((Nat.gcd (c : ℕ) d : ℕ) : ℂ) ^ P)⁻¹ *
    (2 * evenDelta P * riemannZeta (-(P : ℂ)))) * hcp

private lemma pnat_cpow_mul_diophantineSum_zpow_of_not_dvd_pt {n : ℤ} (hn : n ≠ 0) (r₂ : ℂ)
    {d : ℕ} (hd : 0 < d) {P : ℤ} (hP : P ≤ -2) (c : ℕ+) :
    ((c : ℕ) : ℂ) ^ r₂ * diophantineSum n (c : ℕ) d (fun k ↦ (k : ℂ) ^ P) =
      (-1 : ℂ) ^ (P + 1) * (n : ℂ) ^ P * (((c : ℕ) : ℂ) ^ r₂ * dvdDelta (c : ℕ) n) +
        if (Nat.gcd (c : ℕ) d : ℤ) ∣ n then
          ((c : ℕ) : ℂ) ^ (r₂ + (P : ℂ)) *
            (((d / Nat.gcd (c : ℕ) d : ℕ) : ℂ) ^ P *
              ∑' m : ℤ, (((m : ℝ) + shiftU n (c : ℕ) d : ℝ) : ℂ) ^ P)
        else 0 := by
  by_cases hgcd : (Nat.gcd (c : ℕ) d : ℤ) ∣ n
  · rw [ite_eq_left hgcd, diophantineSum_zpow_of_gcd_dvd hn c.pos hd hgcd hP,
      scaleV_cast_zpow_eq_div_gcd (c : ℕ) hd P]
    have hc_ne : ((c : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr c.ne_zero
    have hcp : ((c : ℕ) : ℂ) ^ r₂ * ((c : ℕ) : ℂ) ^ P = ((c : ℕ) : ℂ) ^ (r₂ + (P : ℂ)) := by
      rw [← Complex.cpow_intCast, ← Complex.cpow_add _ _ hc_ne]
    rw [mul_add]
    linear_combination (((d / Nat.gcd (c : ℕ) d : ℕ) : ℂ) ^ P *
      ∑' m : ℤ, (((m : ℝ) + shiftU n (c : ℕ) d : ℝ) : ℂ) ^ P) * hcp
  · have hnc : ¬ ((c : ℕ) : ℤ) ∣ n := fun hcn ↦ hgcd <|
      dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left (c : ℕ) d)) hcn
    rw [ite_eq_right hgcd, diophantineSum_of_not_dvd hgcd, dvdDelta_of_not_dvd hnc]; ring

private lemma offDivisorG_summable_and_bound (n : ℤ) (r₂ : ℂ) {d : ℕ} (hd : 0 < d)
    (hndvd : ¬ (d : ℤ) ∣ n) {P : ℤ} (hP : P ≤ -2) (hr₂P : r₂.re + (P : ℝ) < -1) :
    let g : ℕ → ℂ := fun c ↦
      if (Nat.gcd c d : ℤ) ∣ n then
        (c : ℂ) ^ (r₂ + (P : ℂ)) *
          (((d / Nat.gcd c d : ℕ) : ℂ) ^ P *
            ∑' m : ℤ, (((m : ℝ) + shiftU n c d : ℝ) : ℂ) ^ P)
      else 0
    Summable (fun c : ℕ+ ↦ g (c : ℕ)) ∧
      ‖∑' c : ℕ+, g (c : ℕ)‖ ≤
        (1 + (2 : ℝ) ^ (1 - P) * ∑' k : ℕ+, ((k : ℕ) : ℝ) ^ P) *
          ∑' c : ℕ+, ((c : ℕ) : ℝ) ^ (r₂.re + (P : ℝ)) := by
  intro g
  set M : ℝ := 1 + (2 : ℝ) ^ (1 - P) * ∑' k : ℕ+, ((k : ℕ) : ℝ) ^ P
  have hM_nonneg : 0 ≤ M := add_nonneg zero_le_one (mul_nonneg (zpow_nonneg zero_le_two _)
    (tsum_nonneg fun k ↦ zpow_nonneg (Nat.cast_nonneg (k : ℕ)) P))
  have hmaj : Summable (fun c : ℕ+ ↦ M * ((c : ℕ) : ℝ) ^ (r₂.re + (P : ℝ))) :=
    (summable_pnat_rpow_of_lt_neg_one hr₂P).mul_left M
  have hle : ∀ c : ℕ+, ‖g (c : ℕ)‖ ≤ M * ((c : ℕ) : ℝ) ^ (r₂.re + (P : ℝ)) := fun c ↦ by
    dsimp only [g]
    split_ifs with hgcd
    · rw [norm_mul, Complex.norm_natCast_cpow_of_pos c.pos, add_re, intCast_re, mul_comm M]
      exact mul_le_mul_of_nonneg_left
        (norm_div_gcd_zpow_mul_tsum_le hd.ne' hgcd hndvd hP)
        (Real.rpow_nonneg (Nat.cast_nonneg (c : ℕ)) _)
    · rw [norm_zero]
      exact mul_nonneg hM_nonneg (Real.rpow_nonneg (Nat.cast_nonneg (c : ℕ)) _)
  have hg : Summable (fun c : ℕ+ ↦ g (c : ℕ)) := Summable.of_norm_bounded hmaj hle
  refine ⟨hg, ?_⟩
  calc ‖∑' c : ℕ+, g (c : ℕ)‖
      ≤ ∑' c : ℕ+, ‖g (c : ℕ)‖ := norm_tsum_le_tsum_norm hg.norm
    _ ≤ ∑' c : ℕ+, M * ((c : ℕ) : ℝ) ^ (r₂.re + (P : ℝ)) := hg.norm.tsum_le_tsum hle hmaj
    _ = M * ∑' c : ℕ+, ((c : ℕ) : ℝ) ^ (r₂.re + (P : ℝ)) := tsum_mul_left

private lemma offDivisorG_tsum_eq (n : ℤ) (r₂ : ℂ) {d : ℕ} (hd : 0 < d)
    (hndvd : ¬ (d : ℤ) ∣ n) {P : ℤ} (hP : P ≤ -2) (hr₂P : r₂.re + (P : ℝ) < -1) :
    (∑' c : ℕ+,
        if (Nat.gcd (c : ℕ) d : ℤ) ∣ n then
          ((c : ℕ) : ℂ) ^ (r₂ + (P : ℂ)) *
            (((d / Nat.gcd (c : ℕ) d : ℕ) : ℂ) ^ P *
              ∑' m : ℤ, (((m : ℝ) + shiftU n (c : ℕ) d : ℝ) : ℂ) ^ P)
        else 0) =
      (d : ℂ) ^ (r₂ + 2 * (P : ℂ)) *
        ∑ c' ∈ (Finset.Icc 1 d).filter (fun c' ↦ (Nat.gcd c' d : ℤ) ∣ n),
          (HurwitzZeta.complexHurwitzZeta (-r₂ - (P : ℂ)) (((c' : ℕ) : ℂ) / (d : ℂ)) /
            ((Nat.gcd c' d : ℕ) : ℂ) ^ P) *
            ∑' m : ℤ, (((m : ℝ) + shiftU n c' d : ℝ) : ℂ) ^ P := by
  let g : ℕ → ℂ := fun c ↦
    if (Nat.gcd c d : ℤ) ∣ n then
      (c : ℂ) ^ (r₂ + (P : ℂ)) *
        (((d / Nat.gcd c d : ℕ) : ℂ) ^ P *
          ∑' m : ℤ, (((m : ℝ) + shiftU n c d : ℝ) : ℂ) ^ P)
    else 0
  have hg : Summable (fun c : ℕ+ ↦ g (c : ℕ)) :=
    (offDivisorG_summable_and_bound n r₂ hd hndvd hP hr₂P).1
  have hcongr : (∑' c : ℕ+, g (c : ℕ)) =
      ∑' c : ℕ+, if (Nat.gcd (c : ℕ) d : ℤ) ∣ n then g (c : ℕ) else 0 :=
    tsum_congr fun c ↦ by dsimp only [g]; split_ifs <;> rfl
  change (∑' c : ℕ+, g (c : ℕ)) = _
  rw [hcongr, tsum_pnat_gcd_dvd_eq_sum_Icc_tsum hd hg, Finset.mul_sum]
  have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hre : 1 < (-r₂ - (P : ℂ)).re := by simp only [sub_re, neg_re, intCast_re]; linarith
  refine Finset.sum_congr rfl fun c' hc' ↦ ?_
  obtain ⟨hc'Icc, hgcd⟩ := Finset.mem_filter.mp hc'
  have hc'pos : 0 < c' := (Finset.mem_Icc.mp hc'Icc).1
  have hinner : (∑' j : ℕ, g (c' + j * d)) =
      (d : ℂ) ^ (r₂ + (P : ℂ)) *
        HurwitzZeta.complexHurwitzZeta (-r₂ - (P : ℂ)) (((c' : ℕ) : ℂ) / (d : ℂ)) *
        (((d / Nat.gcd c' d : ℕ) : ℂ) ^ P *
          ∑' m : ℤ, (((m : ℝ) + shiftU n c' d : ℝ) : ℂ) ^ P) := by
    have hterm : ∀ j : ℕ, g (c' + j * d) =
        ((d : ℂ) ^ (r₂ + (P : ℂ)) *
            ((j : ℂ) + ((c' : ℕ) : ℂ) / (d : ℂ)) ^ (-(-r₂ - (P : ℂ)))) *
          (((d / Nat.gcd c' d : ℕ) : ℂ) ^ P *
            ∑' m : ℤ, (((m : ℝ) + shiftU n c' d : ℝ) : ℂ) ^ P) := fun j ↦ by
      dsimp only [g]
      rw [Nat.gcd_add_mul_right_left, ite_eq_left hgcd, shiftU_add_mul_self]
      congr 1
      have hfac : ((c' + j * d : ℕ) : ℂ) =
          ((d : ℝ) : ℂ) * (((j : ℝ) + (c' : ℝ) / (d : ℝ) : ℝ) : ℂ) := by
        push_cast; field_simp [hd_ne]; ring
      rw [hfac, Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg d) (by positivity)]
      push_cast; congr 2; ring
    simp_rw [hterm]
    rw [tsum_mul_right, tsum_mul_left, ← HurwitzZeta.complexHurwitzZeta_eq_tsum_of_one_lt_re hre]
  rw [hinner, Nat.cast_div (Nat.gcd_dvd_right c' d)
      (Nat.cast_ne_zero.mpr (Nat.gcd_pos_of_pos_right c' hd).ne'), div_zpow]
  have hdpow : (d : ℂ) ^ (r₂ + 2 * (P : ℂ)) = (d : ℂ) ^ (r₂ + (P : ℂ)) * (d : ℂ) ^ P := by
    rw [← Complex.cpow_intCast, ← Complex.cpow_add _ _ hd_ne]; congr 1; ring
  rw [hdpow]; ring

/-! ### 1. Lemma 3.1: Inner Diophantine Sum Over `c : ℕ+` -/

/-- Absolute summability of the inner Diophantine sum over `c : ℕ+` in Lemma 3.1 for `n ≠ 0`,
`0 < d`, `P ≤ -2`, and `r₂.re + P < -1`. -/
theorem summable_pnat_cpow_mul_diophantineSum_zpow {n : ℤ} (hn : n ≠ 0) (r₂ : ℂ)
    {d : ℕ} (hd : 0 < d) {P : ℤ} (hP : P ≤ -2) (hr₂P : r₂.re + (P : ℝ) < -1) :
    Summable (fun c : ℕ+ ↦
      ((c : ℕ) : ℂ) ^ r₂ * diophantineSum n (c : ℕ) d (fun k ↦ (k : ℂ) ^ P)) := by
  have hterm1 := summable_pnat_dvd_term hn r₂ P
  by_cases hdn : (d : ℤ) ∣ n
  · have hre : 1 < (-r₂ + -(P : ℂ)).re := by simp only [add_re, neg_re, intCast_re]; linarith
    have hterm2 := (LSeries.summable_gcd_cpow_div_cpow hd.ne' hre).mul_left
      (2 * (d : ℂ) ^ P * evenDelta P * riemannZeta (-(P : ℂ)))
    exact (hterm1.add hterm2).congr fun c ↦
      (pnat_cpow_mul_diophantineSum_zpow_of_dvd_pt hn r₂ hd hdn hP c).symm
  · have hterm2 := (offDivisorG_summable_and_bound n r₂ hd hdn hP hr₂P).1
    exact (hterm1.add hterm2).congr fun c ↦
      (pnat_cpow_mul_diophantineSum_zpow_of_not_dvd_pt hn r₂ hd hP c).symm

/-- Lemma 3.1 (`\label{lemma:ldn_is_equal_to_something_poly}`), divisor case `d ∣ n`: exact
evaluation of `∑' c : ℕ+, c ^ r₂ * diophantineSum n c d (· ^ P)` via `LSeries.gcdEulerProduct`. -/
theorem tsum_pnat_cpow_mul_diophantineSum_zpow_of_dvd {n : ℤ} (hn : n ≠ 0) (r₂ : ℂ)
    {d : ℕ} (hd : 0 < d) (hdn : (d : ℤ) ∣ n) {P : ℤ} (hP : P ≤ -2)
    (hr₂P : r₂.re + (P : ℝ) < -1) :
    (∑' c : ℕ+, ((c : ℕ) : ℂ) ^ r₂ * diophantineSum n (c : ℕ) d (fun k ↦ (k : ℂ) ^ P)) =
      (-1 : ℂ) ^ (P + 1) * (n : ℂ) ^ P * intSigma r₂ n +
        2 * (d : ℂ) ^ P * evenDelta P * riemannZeta (-(P : ℂ)) *
          riemannZeta (-r₂ - (P : ℂ)) * LSeries.gcdEulerProduct d (-r₂) (-(P : ℂ)) := by
  have hre : 1 < (-r₂ + -(P : ℂ)).re := by simp only [add_re, neg_re, intCast_re]; linarith
  have hterm1 := summable_pnat_dvd_term hn r₂ P
  have hterm2 := (LSeries.summable_gcd_cpow_div_cpow hd.ne' hre).mul_left
    (2 * (d : ℂ) ^ P * evenDelta P * riemannZeta (-(P : ℂ)))
  rw [show (fun c : ℕ+ ↦ ((c : ℕ) : ℂ) ^ r₂ * diophantineSum n (c : ℕ) d (fun k ↦ (k : ℂ) ^ P)) =
        _ from funext (pnat_cpow_mul_diophantineSum_zpow_of_dvd_pt hn r₂ hd hdn hP),
    hterm1.tsum_add hterm2, tsum_mul_left, tsum_pnat_cpow_mul_dvdDelta_eq_intSigma hn r₂,
    tsum_mul_left, tsum_pnat_gcd_cpow_div_cpow hd hre, show -r₂ + -(P : ℂ) = -r₂ - (P : ℂ) by ring]
  ring

/-- Lemma 3.1 (`\label{lemma:ldn_is_equal_to_something_poly}`), non-divisor case `¬ (d : ℤ) ∣ n`:
exact evaluation via residue regrouping and `HurwitzZeta.complexHurwitzZeta`. -/
theorem tsum_pnat_cpow_mul_diophantineSum_zpow_of_not_dvd {n : ℤ} (hn : n ≠ 0) (r₂ : ℂ)
    {d : ℕ} (hd : 0 < d) (hndvd : ¬ (d : ℤ) ∣ n) {P : ℤ} (hP : P ≤ -2)
    (hr₂P : r₂.re + (P : ℝ) < -1) :
    (∑' c : ℕ+, ((c : ℕ) : ℂ) ^ r₂ * diophantineSum n (c : ℕ) d (fun k ↦ (k : ℂ) ^ P)) =
      (-1 : ℂ) ^ (P + 1) * (n : ℂ) ^ P * intSigma r₂ n +
        (d : ℂ) ^ (r₂ + 2 * (P : ℂ)) *
          ∑ c' ∈ (Finset.Icc 1 d).filter (fun c' ↦ (Nat.gcd c' d : ℤ) ∣ n),
            (HurwitzZeta.complexHurwitzZeta (-r₂ - (P : ℂ)) (((c' : ℕ) : ℂ) / (d : ℂ)) /
              ((Nat.gcd c' d : ℕ) : ℂ) ^ P) *
              ∑' m : ℤ, (((m : ℝ) + shiftU n c' d : ℝ) : ℂ) ^ P := by
  have hterm1 := summable_pnat_dvd_term hn r₂ P
  have hterm2 := (offDivisorG_summable_and_bound n r₂ hd hndvd hP hr₂P).1
  rw [show (fun c : ℕ+ ↦ ((c : ℕ) : ℂ) ^ r₂ * diophantineSum n (c : ℕ) d (fun k ↦ (k : ℂ) ^ P)) =
        _ from funext (pnat_cpow_mul_diophantineSum_zpow_of_not_dvd_pt hn r₂ hd hP),
    hterm1.tsum_add hterm2, tsum_mul_left, tsum_pnat_cpow_mul_dvdDelta_eq_intSigma hn r₂,
    offDivisorG_tsum_eq n r₂ hd hndvd hP hr₂P]

/-- Bridge from `HurwitzZeta.complexHurwitzZeta` at `c' / d` (`c' ∈ Finset.Icc 1 d`) to Mathlib's
`HurwitzZeta.hurwitzZeta` on `UnitAddCircle`. -/
theorem complexHurwitzZeta_natCast_div_eq_hurwitzZeta {c' d : ℕ} (hc' : c' ∈ Finset.Icc 1 d)
    {s : ℂ} (hs : s ≠ 1) :
    HurwitzZeta.complexHurwitzZeta s (((c' : ℕ) : ℂ) / (d : ℂ)) =
      HurwitzZeta.hurwitzZeta ((((c' : ℕ) : ℝ) / (d : ℝ) : ℝ) : UnitAddCircle) s := by
  obtain ⟨hc1, hcd⟩ := Finset.mem_Icc.mp hc'
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hc_pos : (0 : ℝ) < (c' : ℝ) := Nat.cast_pos.mpr (by omega)
  have hmem : ((c' : ℝ) / (d : ℝ)) ∈ Set.Ioc (0 : ℝ) 1 :=
    ⟨div_pos hc_pos hd_pos, (div_le_one hd_pos).mpr (Nat.cast_le.mpr hcd)⟩
  simpa [Complex.ofReal_div, Complex.ofReal_natCast] using
    HurwitzZeta.complexHurwitzZeta_ofReal_eq_hurwitzZeta hmem hs

/-! ### 2. Theorem 1.1: Exact Shifted Convolution Evaluation -/

private lemma summable_pnat_prod_zpow_weight {r₂ : ℂ} {P : ℤ} (hP : P ≤ -2)
    (hr₂P : r₂.re + (P : ℝ) < -1) :
    Summable (fun x : ℕ+ × ℕ+ ↦
      ((x.1 : ℕ) : ℝ) ^ r₂.re * ‖((((x.2 : ℕ) : ℤ) * ((x.1 : ℕ) : ℤ) : ℤ) : ℂ) ^ P‖) := by
  have h1 : Summable (fun c : ℕ+ ↦ ((c : ℕ) : ℝ) ^ (r₂.re + (P : ℝ))) :=
    summable_pnat_rpow_of_lt_neg_one hr₂P
  have hP_lt : (P : ℝ) < -1 := by exact_mod_cast (by omega : P < -1)
  have h2 : Summable (fun b : ℕ+ ↦ ((b : ℕ) : ℝ) ^ P) :=
    (summable_pnat_rpow_of_lt_neg_one hP_lt).congr fun b ↦ Real.rpow_intCast ((b : ℕ) : ℝ) P
  have hprod : Summable (fun x : ℕ+ × ℕ+ ↦
      ((x.1 : ℕ) : ℝ) ^ (r₂.re + (P : ℝ)) * ((x.2 : ℕ) : ℝ) ^ P) :=
    h1.mul_of_nonneg h2
      (fun c ↦ Real.rpow_nonneg (Nat.cast_nonneg (c : ℕ)) _)
      (fun b ↦ zpow_nonneg (Nat.cast_nonneg (b : ℕ)) P)
  refine hprod.congr fun x ↦ ?_
  have hc_pos : (0 : ℝ) < ((x.1 : ℕ) : ℝ) := Nat.cast_pos.mpr x.1.pos
  rw [Int.cast_mul, Int.cast_natCast, Int.cast_natCast, norm_zpow, norm_mul, Complex.norm_natCast,
    Complex.norm_natCast, mul_zpow, ← Real.rpow_intCast ((x.1 : ℕ) : ℝ) P, Real.rpow_add hc_pos]
  ring

/-- Absolute summability of the polynomial-weighted shifted convolution series in Theorem 1.1 for
`r₁.re < -1`, `P ≤ -2`, and `r₂.re + P < -1`. -/
theorem summable_shiftedConv_zpow {n : ℤ} {r₁ r₂ : ℂ} (hr₁ : r₁.re < -1)
    {P : ℤ} (hP : P ≤ -2) (hr₂P : r₂.re + (P : ℝ) < -1) :
    Summable (fun p : ShiftedConvPair n ↦
      intSigma r₁ p.fst * intSigma r₂ p.snd * (p.snd : ℂ) ^ P) :=
  (summable_shiftedConv_and_unfold (n := n) (w := fun k : ℤ ↦ (k : ℂ) ^ P) hr₁
    (fun k ↦ by rw [Int.cast_neg, norm_zpow, norm_neg, ← norm_zpow])
    (summable_pnat_prod_zpow_weight hP hr₂P)).2

/-- Absolute summability of the off-divisor (`d ∤ n`) third term in Theorem 1.1 for `r₁.re < -1`,
`P ≤ -2`, and `r₂.re + P < -1`. -/
theorem summable_polyOffDivisorTerm {n : ℤ} {r₁ r₂ : ℂ} (hr₁ : r₁.re < -1)
    {P : ℤ} (hP : P ≤ -2) (hr₂P : r₂.re + (P : ℝ) < -1) :
    Summable (fun d : ℕ+ ↦
      if ¬ ((d : ℕ) : ℤ) ∣ n then
        ((d : ℕ) : ℂ) ^ (r₁ + r₂ + 2 * (P : ℂ)) *
          ∑ c' ∈ (Finset.Icc 1 (d : ℕ)).filter (fun c' ↦ (Nat.gcd c' (d : ℕ) : ℤ) ∣ n),
            (HurwitzZeta.complexHurwitzZeta (-r₂ - (P : ℂ))
                (((c' : ℕ) : ℂ) / ((d : ℕ) : ℂ)) /
              ((Nat.gcd c' (d : ℕ) : ℕ) : ℂ) ^ P) *
              ∑' m : ℤ, (((m : ℝ) + shiftU n c' (d : ℕ) : ℝ) : ℂ) ^ P
      else 0) := by
  set C : ℝ := (1 + (2 : ℝ) ^ (1 - P) * ∑' k : ℕ+, ((k : ℕ) : ℝ) ^ P) *
    ∑' c : ℕ+, ((c : ℕ) : ℝ) ^ (r₂.re + (P : ℝ))
  have hC_nonneg : 0 ≤ C := mul_nonneg
    (add_nonneg zero_le_one (mul_nonneg (zpow_nonneg zero_le_two _)
      (tsum_nonneg fun k ↦ zpow_nonneg (Nat.cast_nonneg (k : ℕ)) P)))
    (tsum_nonneg fun c ↦ Real.rpow_nonneg (Nat.cast_nonneg (c : ℕ)) _)
  have hmaj : Summable (fun d : ℕ+ ↦ ((d : ℕ) : ℝ) ^ r₁.re * C) :=
    (summable_pnat_rpow_of_lt_neg_one hr₁).mul_right C
  refine Summable.of_norm_bounded hmaj fun d ↦ ?_
  by_cases hdn : ((d : ℕ) : ℤ) ∣ n
  · rw [ite_eq_right (not_not.mpr hdn), norm_zero]
    exact mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg (d : ℕ)) _) hC_nonneg
  · rw [ite_eq_left hdn]
    have hd_ne : ((d : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr d.ne_zero
    have hexp : ((d : ℕ) : ℂ) ^ (r₁ + r₂ + 2 * (P : ℂ)) =
        ((d : ℕ) : ℂ) ^ r₁ * ((d : ℕ) : ℂ) ^ (r₂ + 2 * (P : ℂ)) := by
      rw [← Complex.cpow_add _ _ hd_ne]; congr 1; ring
    rw [hexp, mul_assoc, ← offDivisorG_tsum_eq n r₂ d.pos hdn hP hr₂P, norm_mul,
      Complex.norm_natCast_cpow_of_pos d.pos]
    exact mul_le_mul_of_nonneg_left
      (offDivisorG_summable_and_bound n r₂ d.pos hdn hP hr₂P).2
      (Real.rpow_nonneg (Nat.cast_nonneg (d : ℕ)) _)

private lemma diophantineSum_neg_zpow (n : ℤ) (c d : ℕ) (P : ℤ) :
    diophantineSum n c d (fun k ↦ ((-k : ℤ) : ℂ) ^ P) =
      (-1 : ℂ) ^ P * diophantineSum n c d (fun k ↦ (k : ℂ) ^ P) := by
  rw [diophantineSum_def, diophantineSum_def, ← tsum_mul_left]
  refine tsum_congr fun q ↦ ?_
  rw [Int.cast_neg, neg_eq_neg_one_mul, mul_zpow]

/-- **Theorem 1.1 (`\label{thm:final_exact_result}`, `\eqref{eq:target_sum1}`)**: exact three-term
evaluation of the polynomial-weighted shifted convolution sum for `n ≠ 0`, `r₁.re < -1`, `P ≤ -2`,
and `r₂.re + P < -1`. -/
theorem shiftedConv_zpow_eq {n : ℤ} (hn : n ≠ 0) {r₁ r₂ : ℂ} (hr₁ : r₁.re < -1)
    {P : ℤ} (hP : P ≤ -2) (hr₂P : r₂.re + (P : ℝ) < -1) :
    (∑' p : ShiftedConvPair n, intSigma r₁ p.fst * intSigma r₂ p.snd * (p.snd : ℂ) ^ P) =
      -(n : ℂ) ^ P * intSigma r₂ n * riemannZeta (-r₁) +
      (-1 : ℂ) ^ P * 2 * evenDelta P * riemannZeta (-(P : ℂ)) * riemannZeta (-r₂ - (P : ℂ)) *
        (∑ d ∈ n.natAbs.divisors,
          (d : ℂ) ^ (r₁ + (P : ℂ)) * LSeries.gcdEulerProduct d (-r₂) (-(P : ℂ))) +
      (-1 : ℂ) ^ P * ∑' d : ℕ+, if ¬ ((d : ℕ) : ℤ) ∣ n then
        ((d : ℕ) : ℂ) ^ (r₁ + r₂ + 2 * (P : ℂ)) *
          ∑ c' ∈ (Finset.Icc 1 (d : ℕ)).filter (fun c' ↦ (Nat.gcd c' (d : ℕ) : ℤ) ∣ n),
            (HurwitzZeta.complexHurwitzZeta (-r₂ - (P : ℂ))
                (((c' : ℕ) : ℂ) / ((d : ℕ) : ℂ)) /
              ((Nat.gcd c' (d : ℕ) : ℕ) : ℂ) ^ P) *
              ∑' m : ℤ, (((m : ℝ) + shiftU n c' (d : ℕ) : ℝ) : ℂ) ^ P
        else 0 := by
  rw [tsum_shiftedConv_eq_tsum_pnat_diophantineSum (n := n) (w := fun k : ℤ ↦ (k : ℂ) ^ P) hr₁
    (fun k ↦ by rw [Int.cast_neg, norm_zpow, norm_neg, ← norm_zpow])
    (summable_pnat_prod_zpow_weight hP hr₂P)]
  have hsign_pull :
      (∑' d : ℕ+, ((d : ℕ) : ℂ) ^ r₁ *
          ∑' c : ℕ+, ((c : ℕ) : ℂ) ^ r₂ *
            diophantineSum n (c : ℕ) (d : ℕ) (fun k ↦ ((-k : ℤ) : ℂ) ^ P)) =
      (-1 : ℂ) ^ P * ∑' d : ℕ+, ((d : ℕ) : ℂ) ^ r₁ *
        ∑' c : ℕ+, ((c : ℕ) : ℂ) ^ r₂ *
          diophantineSum n (c : ℕ) (d : ℕ) (fun k ↦ (k : ℂ) ^ P) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun d ↦ ?_
    simp_rw [diophantineSum_neg_zpow, ← mul_assoc, mul_comm _ ((-1 : ℂ) ^ P), mul_assoc,
      tsum_mul_left]
    ring
  rw [hsign_pull]
  let A : ℕ+ → ℂ := fun d ↦
    ((d : ℕ) : ℂ) ^ r₁ * ((-1 : ℂ) ^ (P + 1) * (n : ℂ) ^ P * intSigma r₂ n)
  let B : ℕ+ → ℂ := fun d ↦
    if ((d : ℕ) : ℤ) ∣ n then
      ((d : ℕ) : ℂ) ^ r₁ *
        (2 * ((d : ℕ) : ℂ) ^ P * evenDelta P * riemannZeta (-(P : ℂ)) *
          riemannZeta (-r₂ - (P : ℂ)) * LSeries.gcdEulerProduct (d : ℕ) (-r₂) (-(P : ℂ)))
    else 0
  let C : ℕ+ → ℂ := fun d ↦
    if ¬ ((d : ℕ) : ℤ) ∣ n then
      ((d : ℕ) : ℂ) ^ (r₁ + r₂ + 2 * (P : ℂ)) *
        ∑ c' ∈ (Finset.Icc 1 (d : ℕ)).filter (fun c' ↦ (Nat.gcd c' (d : ℕ) : ℤ) ∣ n),
          (HurwitzZeta.complexHurwitzZeta (-r₂ - (P : ℂ))
              (((c' : ℕ) : ℂ) / ((d : ℕ) : ℂ)) /
            ((Nat.gcd c' (d : ℕ) : ℕ) : ℂ) ^ P) *
            ∑' m : ℤ, (((m : ℝ) + shiftU n c' (d : ℕ) : ℝ) : ℂ) ^ P
    else 0
  have hA : Summable A := (summable_pnat_cpow_of_re_lt_neg_one hr₁).mul_right _
  have hB : Summable B := by
    let fS : n.natAbs.divisors → ℕ+ := fun x ↦ ⟨x.1, Nat.pos_of_mem_divisors x.2⟩
    let S : Finset ℕ+ := n.natAbs.divisors.attach.map
      ⟨fS, fun _ _ h ↦ Subtype.ext (congrArg (fun u : ℕ+ ↦ (u : ℕ)) h)⟩
    refine summable_of_ne_finset_zero (s := S) fun d hd ↦ ?_
    dsimp only [B]; rw [ite_eq_right_iff]; intro hdn
    refine absurd ?_ hd
    simp only [S, fS, Finset.mem_map, Finset.mem_attach, true_and, Subtype.exists]
    exact ⟨(d : ℕ), Nat.mem_divisors.mpr ⟨Int.ofNat_dvd_left.mp hdn, Int.natAbs_ne_zero.mpr hn⟩,
      Subtype.ext rfl⟩
  have hC : Summable C := summable_polyOffDivisorTerm hr₁ hP hr₂P
  have hsplit : (fun d : ℕ+ ↦ ((d : ℕ) : ℂ) ^ r₁ *
        ∑' c : ℕ+, ((c : ℕ) : ℂ) ^ r₂ *
          diophantineSum n (c : ℕ) (d : ℕ) (fun k ↦ (k : ℂ) ^ P)) =
      fun d : ℕ+ ↦ A d + B d + C d := by
    ext d
    by_cases hdn : ((d : ℕ) : ℤ) ∣ n
    · rw [tsum_pnat_cpow_mul_diophantineSum_zpow_of_dvd hn r₂ d.pos hdn hP hr₂P]
      dsimp only [A, B, C]
      rw [ite_eq_left hdn, ite_eq_right (not_not.mpr hdn), add_zero, mul_add]
    · rw [tsum_pnat_cpow_mul_diophantineSum_zpow_of_not_dvd hn r₂ d.pos hdn hP hr₂P]
      dsimp only [A, B, C]
      rw [ite_eq_right hdn, ite_eq_left hdn, add_zero, mul_add]
      congr 1
      rw [← mul_assoc, ← Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr d.ne_zero),
        show r₁ + (r₂ + 2 * (P : ℂ)) = r₁ + r₂ + 2 * (P : ℂ) by ring]
  have hA_tsum : (∑' d : ℕ+, A d) =
      riemannZeta (-r₁) * ((-1 : ℂ) ^ (P + 1) * (n : ℂ) ^ P * intSigma r₂ n) := by
    dsimp only [A]; rw [tsum_mul_right, tsum_pnat_cpow_eq_riemannZeta hr₁]
  have hB_tsum : (∑' d : ℕ+, B d) =
      2 * evenDelta P * riemannZeta (-(P : ℂ)) * riemannZeta (-r₂ - (P : ℂ)) *
        ∑ d ∈ n.natAbs.divisors,
          (d : ℂ) ^ (r₁ + (P : ℂ)) * LSeries.gcdEulerProduct d (-r₂) (-(P : ℂ)) := by
    rw [tsum_pnat_eq_sum_divisors_add_not_dvd hn hB]
    have hzero : (∑' d : ℕ+, if ¬ ((d : ℕ) : ℤ) ∣ n then B d else 0) = 0 := by
      rw [← tsum_zero (α := ℂ) (β := ℕ+)]
      exact tsum_congr fun d ↦ by dsimp only [B]; by_cases h : ((d : ℕ) : ℤ) ∣ n <;> simp [h]
    rw [hzero, add_zero, Finset.mul_sum, ← Finset.sum_attach n.natAbs.divisors]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    have hdn : (d.1 : ℤ) ∣ n := Int.ofNat_dvd_left.mpr (Nat.dvd_of_mem_divisors d.2)
    have hd_ne : (d.1 : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_of_mem_divisors d.2).ne'
    have hBd : B ⟨d.1, Nat.pos_of_mem_divisors d.2⟩ =
        (d.1 : ℂ) ^ r₁ * (2 * (d.1 : ℂ) ^ P * evenDelta P * riemannZeta (-(P : ℂ)) *
          riemannZeta (-r₂ - (P : ℂ)) * LSeries.gcdEulerProduct d.1 (-r₂) (-(P : ℂ))) := by
      change (if (d.1 : ℤ) ∣ n then _ else 0) = _; exact ite_eq_left hdn
    have hpow : (d.1 : ℂ) ^ r₁ * (d.1 : ℂ) ^ P = (d.1 : ℂ) ^ (r₁ + (P : ℂ)) := by
      rw [← Complex.cpow_intCast, ← Complex.cpow_add _ _ hd_ne]
    rw [hBd]
    linear_combination (2 * evenDelta P * riemannZeta (-(P : ℂ)) * riemannZeta (-r₂ - (P : ℂ)) *
      LSeries.gcdEulerProduct d.1 (-r₂) (-(P : ℂ))) * hpow
  have hsign_sq : (-1 : ℂ) ^ P * (-1 : ℂ) ^ (P + 1) = -1 := by
    rw [← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), show P + (P + 1) = 2 * P + 1 by ring,
      neg_one_zpow_add_one, neg_one_zpow_two_mul]
  rw [hsplit, (hA.add hB).tsum_add hC, hA.tsum_add hB, hA_tsum, hB_tsum]
  linear_combination (riemannZeta (-r₁) * (n : ℂ) ^ P * intSigma r₂ n) * hsign_sq

/-- Real-exponent specialization (`r₂ : ℝ`) of Theorem 1.1 matching the stated real parameter
`r₂ ∈ ℝ` in `Draft3.tex`. -/
theorem shiftedConv_zpow_eq_ofReal {n : ℤ} (hn : n ≠ 0) {r₁ : ℂ} (hr₁ : r₁.re < -1)
    {r₂ : ℝ} {P : ℤ} (hP : P ≤ -2) (hr₂P : r₂ + (P : ℝ) < -1) :
    (∑' p : ShiftedConvPair n, intSigma r₁ p.fst * intSigma (r₂ : ℂ) p.snd * (p.snd : ℂ) ^ P) =
      -(n : ℂ) ^ P * intSigma (r₂ : ℂ) n * riemannZeta (-r₁) +
      (-1 : ℂ) ^ P * 2 * evenDelta P * riemannZeta (-(P : ℂ)) *
        riemannZeta (-(r₂ : ℂ) - (P : ℂ)) *
        (∑ d ∈ n.natAbs.divisors,
          (d : ℂ) ^ (r₁ + (P : ℂ)) * LSeries.gcdEulerProduct d (-(r₂ : ℂ)) (-(P : ℂ))) +
      (-1 : ℂ) ^ P * ∑' d : ℕ+, if ¬ ((d : ℕ) : ℤ) ∣ n then
        ((d : ℕ) : ℂ) ^ (r₁ + (r₂ : ℂ) + 2 * (P : ℂ)) *
          ∑ c' ∈ (Finset.Icc 1 (d : ℕ)).filter (fun c' ↦ (Nat.gcd c' (d : ℕ) : ℤ) ∣ n),
            (HurwitzZeta.complexHurwitzZeta (-(r₂ : ℂ) - (P : ℂ))
                (((c' : ℕ) : ℂ) / ((d : ℕ) : ℂ)) /
              ((Nat.gcd c' (d : ℕ) : ℕ) : ℂ) ^ P) *
              ∑' m : ℤ, (((m : ℝ) + shiftU n c' (d : ℕ) : ℝ) : ℂ) ^ P
        else 0 :=
  shiftedConv_zpow_eq hn hr₁ hP (by simpa using hr₂P)

/-! ### 3. Meromorphic Continuations, Integer Agreement, and Holomorphy -/

/-- Meromorphic continuation of the first term `-n ^ P * σ_{r₂}(n) * ζ(-r₁)` in Theorem 1.1. -/
noncomputable def polyTermOne (n : ℤ) (r₁ r₂ P : ℂ) : ℂ :=
  -(n : ℂ) ^ P * intSigma r₂ n * riemannZeta (-r₁)

/-- Definitional unfolding of `polyTermOne`. -/
theorem polyTermOne_def (n : ℤ) (r₁ r₂ P : ℂ) :
    polyTermOne n r₁ r₂ P = -(n : ℂ) ^ P * intSigma r₂ n * riemannZeta (-r₁) := by rfl

/-- Agreement of `polyTermOne` with the integer-exponent first term of Theorem 1.1. -/
@[simp]
theorem polyTermOne_intCast (n : ℤ) (r₁ r₂ : ℂ) (P : ℤ) :
    polyTermOne n r₁ r₂ (P : ℂ) = -(n : ℂ) ^ P * intSigma r₂ n * riemannZeta (-r₁) := by
  rw [polyTermOne_def, Complex.cpow_intCast]

/-- Holomorphy of `r₁ ↦ polyTermOne n r₁ r₂ P` away from `r₁ = -1`. -/
theorem differentiableAt_polyTermOne_left (n : ℤ) {r₁ : ℂ} (hr₁ : r₁ ≠ -1) (r₂ P : ℂ) :
    DifferentiableAt ℂ (fun w ↦ polyTermOne n w r₂ P) r₁ := by
  rw [show (fun w ↦ polyTermOne n w r₂ P) = fun w ↦ -(n : ℂ) ^ P * intSigma r₂ n * riemannZeta (-w)
    from funext fun w ↦ polyTermOne_def n w r₂ P]
  have hneg : -r₁ ≠ 1 := fun h ↦ hr₁ (by linear_combination -h)
  exact ((differentiableAt_riemannZeta hneg).comp r₁ differentiableAt_id.neg).const_mul _

/-- Entireness of `P ↦ polyTermOne n r₁ r₂ P` for every `n ≠ 0`. -/
theorem differentiable_polyTermOne_right {n : ℤ} (hn : n ≠ 0) (r₁ r₂ : ℂ) :
    Differentiable ℂ (fun w ↦ polyTermOne n r₁ r₂ w) := by
  rw [show (fun w ↦ polyTermOne n r₁ r₂ w) =
      fun w ↦ -(n : ℂ) ^ w * intSigma r₂ n * riemannZeta (-r₁)
    from funext fun w ↦ polyTermOne_def n r₁ r₂ w]
  exact (((differentiable_id.const_cpow
    (Or.inl (Int.cast_ne_zero.mpr hn))).neg).mul_const _).mul_const _

/-- Meromorphic continuation of the second term in Theorem 1.1 using Footnote 1's exponential
continuation `evenDeltaCont P = exp (π i P) + 1`. -/
noncomputable def polyTermTwo (n : ℤ) (r₁ r₂ P : ℂ) : ℂ :=
  Complex.exp ((Real.pi : ℂ) * Complex.I * P) * evenDeltaCont P *
    riemannZeta (-P) * riemannZeta (-r₂ - P) *
    ∑ d ∈ n.natAbs.divisors, (d : ℂ) ^ (r₁ + P) * LSeries.gcdEulerProduct d (-r₂) (-P)

/-- Definitional unfolding of `polyTermTwo`. -/
theorem polyTermTwo_def (n : ℤ) (r₁ r₂ P : ℂ) :
    polyTermTwo n r₁ r₂ P =
      Complex.exp ((Real.pi : ℂ) * Complex.I * P) * evenDeltaCont P *
        riemannZeta (-P) * riemannZeta (-r₂ - P) *
        ∑ d ∈ n.natAbs.divisors, (d : ℂ) ^ (r₁ + P) * LSeries.gcdEulerProduct d (-r₂) (-P) := by
  rfl

/-- Agreement of `polyTermTwo` at every integer `P : ℤ` with the second term of Theorem 1.1. -/
@[simp]
theorem polyTermTwo_intCast (n : ℤ) (r₁ r₂ : ℂ) (P : ℤ) :
    polyTermTwo n r₁ r₂ (P : ℂ) =
      (-1 : ℂ) ^ P * 2 * evenDelta P * riemannZeta (-(P : ℂ)) * riemannZeta (-r₂ - (P : ℂ)) *
        ∑ d ∈ n.natAbs.divisors,
          (d : ℂ) ^ (r₁ + (P : ℂ)) * LSeries.gcdEulerProduct d (-r₂) (-(P : ℂ)) := by
  rw [polyTermTwo_def, exp_pi_mul_I_mul_intCast, evenDeltaCont_intCast]; ring

/-- Real-symmetric continuation of the second term in Theorem 1.1 using `cos (π P)` and
`evenDeltaCosCont P = cos (π P) + 1`, whose double zero at odd integers cancels the pole of
`riemannZeta (-P)` at `P = -1`. -/
noncomputable def polyTermTwoCos (n : ℤ) (r₁ r₂ P : ℂ) : ℂ :=
  Complex.cos ((Real.pi : ℂ) * P) * evenDeltaCosCont P *
    riemannZeta (-P) * riemannZeta (-r₂ - P) *
    ∑ d ∈ n.natAbs.divisors, (d : ℂ) ^ (r₁ + P) * LSeries.gcdEulerProduct d (-r₂) (-P)

/-- Definitional unfolding of `polyTermTwoCos`. -/
theorem polyTermTwoCos_def (n : ℤ) (r₁ r₂ P : ℂ) :
    polyTermTwoCos n r₁ r₂ P =
      Complex.cos ((Real.pi : ℂ) * P) * evenDeltaCosCont P *
        riemannZeta (-P) * riemannZeta (-r₂ - P) *
        ∑ d ∈ n.natAbs.divisors, (d : ℂ) ^ (r₁ + P) * LSeries.gcdEulerProduct d (-r₂) (-P) := by
  rfl

/-- Agreement of `polyTermTwoCos` with `polyTermTwo` at every integer `P : ℤ`. -/
theorem polyTermTwoCos_intCast_eq_polyTermTwo (n : ℤ) (r₁ r₂ : ℂ) (P : ℤ) :
    polyTermTwoCos n r₁ r₂ (P : ℂ) = polyTermTwo n r₁ r₂ (P : ℂ) := by
  rw [polyTermTwoCos_def, polyTermTwo_def, cos_pi_mul_intCast, exp_pi_mul_I_mul_intCast,
    evenDeltaCosCont_intCast, evenDeltaCont_intCast]

/-- Agreement of `polyTermTwoCos` at every integer `P : ℤ` with the second term of Theorem 1.1. -/
@[simp]
theorem polyTermTwoCos_intCast (n : ℤ) (r₁ r₂ : ℂ) (P : ℤ) :
    polyTermTwoCos n r₁ r₂ (P : ℂ) =
      (-1 : ℂ) ^ P * 2 * evenDelta P * riemannZeta (-(P : ℂ)) * riemannZeta (-r₂ - (P : ℂ)) *
        ∑ d ∈ n.natAbs.divisors,
          (d : ℂ) ^ (r₁ + (P : ℂ)) * LSeries.gcdEulerProduct d (-r₂) (-(P : ℂ)) := by
  rw [polyTermTwoCos_intCast_eq_polyTermTwo, polyTermTwo_intCast]

private lemma differentiable_divisor_euler_sum_left (n : ℤ) (r₂ P : ℂ) :
    Differentiable ℂ (fun w ↦
      ∑ d ∈ n.natAbs.divisors, (d : ℂ) ^ (w + P) * LSeries.gcdEulerProduct d (-r₂) (-P)) :=
  Differentiable.fun_sum fun _ hd ↦
    ((differentiable_id.add_const P).const_cpow
      (Or.inl (Nat.cast_ne_zero.mpr (Nat.pos_of_mem_divisors hd).ne'))).mul_const _

private lemma differentiable_divisor_euler_sum_right (n : ℤ) (r₁ r₂ : ℂ) :
    Differentiable ℂ (fun w ↦
      ∑ d ∈ n.natAbs.divisors, (d : ℂ) ^ (r₁ + w) * LSeries.gcdEulerProduct d (-r₂) (-w)) :=
  Differentiable.fun_sum fun d hd ↦
    (((differentiable_const r₁).add differentiable_id).const_cpow
      (Or.inl (Nat.cast_ne_zero.mpr (Nat.pos_of_mem_divisors hd).ne'))).mul
      ((LSeries.differentiable_gcdEulerProduct_right d (-r₂)).comp differentiable_neg)

private lemma differentiableAt_polyTermTwo_aux (n : ℤ) (r₁ r₂ : ℂ) {P : ℂ} (hP : P ≠ -1)
    (hr₂P : r₂ + P ≠ -1) {φ ψ : ℂ → ℂ} (hφ : DifferentiableAt ℂ φ P)
    (hψ : DifferentiableAt ℂ ψ P) :
    DifferentiableAt ℂ (fun w ↦
      φ w * ψ w * riemannZeta (-w) * riemannZeta (-r₂ - w) *
        ∑ d ∈ n.natAbs.divisors, (d : ℂ) ^ (r₁ + w) * LSeries.gcdEulerProduct d (-r₂) (-w)) P := by
  have hζ1 : DifferentiableAt ℂ (fun w ↦ riemannZeta (-w)) P :=
    (differentiableAt_riemannZeta fun h ↦ hP (by linear_combination -h)).comp P
      differentiableAt_id.neg
  have hζ2 : DifferentiableAt ℂ (fun w ↦ riemannZeta (-r₂ - w)) P :=
    (differentiableAt_riemannZeta fun h ↦ hr₂P (by linear_combination -h)).comp P
      ((differentiableAt_const (-r₂)).sub differentiableAt_id)
  exact (((hφ.mul hψ).mul hζ1).mul hζ2).mul (differentiable_divisor_euler_sum_right n r₁ r₂ P)

/-- Entireness of `r₁ ↦ polyTermTwo n r₁ r₂ P`. -/
theorem differentiable_polyTermTwo_left (n : ℤ) (r₂ P : ℂ) :
    Differentiable ℂ (fun w ↦ polyTermTwo n w r₂ P) := by
  rw [show (fun w ↦ polyTermTwo n w r₂ P) = _ from funext fun w ↦ polyTermTwo_def n w r₂ P]
  exact (differentiable_divisor_euler_sum_left n r₂ P).const_mul _

/-- Holomorphy of `P ↦ polyTermTwo n r₁ r₂ P` away from `P = -1` and `r₂ + P = -1`. -/
theorem differentiableAt_polyTermTwo_right (n : ℤ) (r₁ r₂ : ℂ) {P : ℂ} (hP : P ≠ -1)
    (hr₂P : r₂ + P ≠ -1) :
    DifferentiableAt ℂ (fun w ↦ polyTermTwo n r₁ r₂ w) P := by
  rw [show (fun w ↦ polyTermTwo n r₁ r₂ w) = _ from funext fun w ↦ polyTermTwo_def n r₁ r₂ w]
  exact differentiableAt_polyTermTwo_aux n r₁ r₂ hP hr₂P
    ((differentiableAt_id.const_mul ((Real.pi : ℂ) * Complex.I)).cexp)
    (differentiable_evenDeltaCont P)

/-- Entireness of `r₁ ↦ polyTermTwoCos n r₁ r₂ P`. -/
theorem differentiable_polyTermTwoCos_left (n : ℤ) (r₂ P : ℂ) :
    Differentiable ℂ (fun w ↦ polyTermTwoCos n w r₂ P) := by
  rw [show (fun w ↦ polyTermTwoCos n w r₂ P) = _ from funext fun w ↦ polyTermTwoCos_def n w r₂ P]
  exact (differentiable_divisor_euler_sum_left n r₂ P).const_mul _

/-- Holomorphy of `P ↦ polyTermTwoCos n r₁ r₂ P` away from `P = -1` and `r₂ + P = -1`. -/
theorem differentiableAt_polyTermTwoCos_right (n : ℤ) (r₁ r₂ : ℂ) {P : ℂ} (hP : P ≠ -1)
    (hr₂P : r₂ + P ≠ -1) :
    DifferentiableAt ℂ (fun w ↦ polyTermTwoCos n r₁ r₂ w) P := by
  rw [show (fun w ↦ polyTermTwoCos n r₁ r₂ w) = _ from funext fun w ↦ polyTermTwoCos_def n r₁ r₂ w]
  exact differentiableAt_polyTermTwo_aux n r₁ r₂ hP hr₂P
    ((differentiableAt_id.const_mul (Real.pi : ℂ)).ccos) (differentiable_evenDeltaCosCont P)

/-- Meromorphic continuation of the off-divisor inner sum in Theorem 1.1 using `bilateralHurwitz`.
-/
noncomputable def polyInnerSum (n : ℤ) (d : ℕ) (r₂ P : ℂ) : ℂ :=
  ∑ c' ∈ (Finset.Icc 1 d).filter (fun c' ↦ (Nat.gcd c' d : ℤ) ∣ n),
    (HurwitzZeta.complexHurwitzZeta (-r₂ - P) (((c' : ℕ) : ℂ) / (d : ℂ)) /
      ((Nat.gcd c' d : ℕ) : ℂ) ^ P) *
      bilateralHurwitz (-P) ((shiftU n c' d : ℝ) : ℂ)

/-- Definitional unfolding of `polyInnerSum`. -/
theorem polyInnerSum_def (n : ℤ) (d : ℕ) (r₂ P : ℂ) :
    polyInnerSum n d r₂ P =
      ∑ c' ∈ (Finset.Icc 1 d).filter (fun c' ↦ (Nat.gcd c' d : ℤ) ∣ n),
        (HurwitzZeta.complexHurwitzZeta (-r₂ - P) (((c' : ℕ) : ℂ) / (d : ℂ)) /
          ((Nat.gcd c' d : ℕ) : ℂ) ^ P) *
          bilateralHurwitz (-P) ((shiftU n c' d : ℝ) : ℂ) := by rfl

/-- Real-symmetric continuation of the off-divisor inner sum in Theorem 1.1 using
`bilateralHurwitzCos`, whose removable singularity at `P = -1` vanishes. -/
noncomputable def polyInnerSumCos (n : ℤ) (d : ℕ) (r₂ P : ℂ) : ℂ :=
  ∑ c' ∈ (Finset.Icc 1 d).filter (fun c' ↦ (Nat.gcd c' d : ℤ) ∣ n),
    (HurwitzZeta.complexHurwitzZeta (-r₂ - P) (((c' : ℕ) : ℂ) / (d : ℂ)) /
      ((Nat.gcd c' d : ℕ) : ℂ) ^ P) *
      bilateralHurwitzCos (-P) ((shiftU n c' d : ℝ) : ℂ)

/-- Definitional unfolding of `polyInnerSumCos`. -/
theorem polyInnerSumCos_def (n : ℤ) (d : ℕ) (r₂ P : ℂ) :
    polyInnerSumCos n d r₂ P =
      ∑ c' ∈ (Finset.Icc 1 d).filter (fun c' ↦ (Nat.gcd c' d : ℤ) ∣ n),
        (HurwitzZeta.complexHurwitzZeta (-r₂ - P) (((c' : ℕ) : ℂ) / (d : ℂ)) /
          ((Nat.gcd c' d : ℕ) : ℂ) ^ P) *
          bilateralHurwitzCos (-P) ((shiftU n c' d : ℝ) : ℂ) := by rfl

/-- Agreement of `polyInnerSumCos` with `polyInnerSum` at every integer `P : ℤ`. -/
theorem polyInnerSumCos_intCast_eq_polyInnerSum (n : ℤ) (d : ℕ) (r₂ : ℂ) (P : ℤ) :
    polyInnerSumCos n d r₂ (P : ℂ) = polyInnerSum n d r₂ (P : ℂ) := by
  rw [polyInnerSumCos_def, polyInnerSum_def]
  refine Finset.sum_congr rfl fun c' _ ↦ ?_
  rw [show -(P : ℂ) = ((-P : ℤ) : ℂ) by push_cast; rfl,
    bilateralHurwitz_intCast_eq_bilateralHurwitzCos]

/-- Agreement of `polyInnerSum` at integer `P ≤ -2` with the inner bilateral series of Theorem 1.1.
-/
theorem polyInnerSum_intCast (n : ℤ) (d : ℕ) (r₂ : ℂ) {P : ℤ} (hP : P ≤ -2) :
    polyInnerSum n d r₂ (P : ℂ) =
      ∑ c' ∈ (Finset.Icc 1 d).filter (fun c' ↦ (Nat.gcd c' d : ℤ) ∣ n),
        (HurwitzZeta.complexHurwitzZeta (-r₂ - (P : ℂ)) (((c' : ℕ) : ℂ) / (d : ℂ)) /
          ((Nat.gcd c' d : ℕ) : ℂ) ^ P) *
          ∑' m : ℤ, (((m : ℝ) + shiftU n c' d : ℝ) : ℂ) ^ P := by
  rw [polyInnerSum_def]
  refine Finset.sum_congr rfl fun c' _ ↦ ?_
  rw [Complex.cpow_intCast, show -(P : ℂ) = ((-P : ℤ) : ℂ) by push_cast; rfl,
    ← tsum_int_add_zpow_neg_eq_bilateralHurwitz (s := -P) (by omega), neg_neg]
  congr 1
  exact tsum_congr fun m ↦ by rw [Complex.ofReal_add, Complex.ofReal_intCast]

/-- Agreement of `polyInnerSumCos` at integer `P ≤ -2` with the inner bilateral series of
Theorem 1.1. -/
theorem polyInnerSumCos_intCast (n : ℤ) (d : ℕ) (r₂ : ℂ) {P : ℤ} (hP : P ≤ -2) :
    polyInnerSumCos n d r₂ (P : ℂ) =
      ∑ c' ∈ (Finset.Icc 1 d).filter (fun c' ↦ (Nat.gcd c' d : ℤ) ∣ n),
        (HurwitzZeta.complexHurwitzZeta (-r₂ - (P : ℂ)) (((c' : ℕ) : ℂ) / (d : ℂ)) /
          ((Nat.gcd c' d : ℕ) : ℂ) ^ P) *
          ∑' m : ℤ, (((m : ℝ) + shiftU n c' d : ℝ) : ℂ) ^ P := by
  rw [polyInnerSumCos_intCast_eq_polyInnerSum, polyInnerSum_intCast n d r₂ hP]

private lemma shiftU_complex_add_int_ne_zero {n : ℤ} {c' d : ℕ} (hd : d ≠ 0)
    (hgcd : (Nat.gcd c' d : ℤ) ∣ n) (hndvd : ¬ (d : ℤ) ∣ n) (m : ℤ) :
    (m : ℂ) + ((shiftU n c' d : ℝ) : ℂ) ≠ 0 := by
  intro h
  have hre : (m : ℝ) + shiftU n c' d = 0 := by
    simpa only [add_re, intCast_re, ofReal_re, zero_re] using congrArg Complex.re h
  exact shiftU_ne_int_of_not_dvd hd hgcd hndvd (-m) (by push_cast; linarith)

private lemma differentiableAt_polyInnerSum_coeff {d c' : ℕ} (hc' : c' ∈ Finset.Icc 1 d)
    (hd : d ≠ 0) (r₂ : ℂ) {P : ℂ} (hr₂P : r₂ + P ≠ -1) :
    DifferentiableAt ℂ (fun w ↦
      HurwitzZeta.complexHurwitzZeta (-r₂ - w) (((c' : ℕ) : ℂ) / (d : ℂ)) /
        ((Nat.gcd c' d : ℕ) : ℂ) ^ w) P := by
  have hc1 : 1 ≤ c' := (Finset.mem_Icc.mp hc').1
  have hre_pos : 0 < (((c' : ℕ) : ℂ) / (d : ℂ)).re := by
    rw [show ((c' : ℕ) : ℂ) / (d : ℂ) = (((c' : ℝ) / (d : ℝ) : ℝ) : ℂ) by push_cast; rfl,
      Complex.ofReal_re]
    exact div_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd))
  have hs_ne : -r₂ - P ≠ 1 := fun h ↦ hr₂P (by linear_combination -h)
  have hnum := (HurwitzZeta.differentiableAt_complexHurwitzZeta_of_re_pos hre_pos hs_ne).comp P
    ((differentiableAt_const (-r₂)).sub differentiableAt_id)
  have hg_ne : ((Nat.gcd c' d : ℕ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.gcd_pos_of_pos_right c' (Nat.pos_of_ne_zero hd)).ne'
  refine hnum.div (differentiableAt_id.const_cpow (Or.inl hg_ne)) ?_
  rw [Complex.cpow_def_of_ne_zero hg_ne]; exact Complex.exp_ne_zero _

/-- Holomorphy of `P ↦ polyInnerSum n d r₂ P` when `d ≠ 0`, `¬ (d : ℤ) ∣ n`, `P ≠ -1`, and
`r₂ + P ≠ -1`. -/
theorem differentiableAt_polyInnerSum {n : ℤ} {d : ℕ} (hd : d ≠ 0) (hndvd : ¬ (d : ℤ) ∣ n)
    (r₂ : ℂ) {P : ℂ} (hP : P ≠ -1) (hr₂P : r₂ + P ≠ -1) :
    DifferentiableAt ℂ (fun w ↦ polyInnerSum n d r₂ w) P := by
  rw [show (fun w ↦ polyInnerSum n d r₂ w) = _ from funext fun w ↦ polyInnerSum_def n d r₂ w]
  have hnegP : -P ≠ 1 := fun h ↦ hP (by linear_combination -h)
  refine DifferentiableAt.fun_sum fun c' hc' ↦ ?_
  obtain ⟨hc'Icc, hgcd⟩ := Finset.mem_filter.mp hc'
  exact (differentiableAt_polyInnerSum_coeff hc'Icc hd r₂ hr₂P).mul <|
    (differentiableAt_bilateralHurwitz (shiftU_complex_add_int_ne_zero hd hgcd hndvd)
      hnegP).comp P differentiableAt_id.neg

/-- Holomorphy of `P ↦ polyInnerSumCos n d r₂ P` when `d ≠ 0`, `¬ (d : ℤ) ∣ n`, `P ≠ -1`, and
`r₂ + P ≠ -1`. -/
theorem differentiableAt_polyInnerSumCos {n : ℤ} {d : ℕ} (hd : d ≠ 0) (hndvd : ¬ (d : ℤ) ∣ n)
    (r₂ : ℂ) {P : ℂ} (hP : P ≠ -1) (hr₂P : r₂ + P ≠ -1) :
    DifferentiableAt ℂ (fun w ↦ polyInnerSumCos n d r₂ w) P := by
  rw [show (fun w ↦ polyInnerSumCos n d r₂ w) = _ from funext fun w ↦ polyInnerSumCos_def n d r₂ w]
  have hnegP : -P ≠ 1 := fun h ↦ hP (by linear_combination -h)
  refine DifferentiableAt.fun_sum fun c' hc' ↦ ?_
  obtain ⟨hc'Icc, hgcd⟩ := Finset.mem_filter.mp hc'
  exact (differentiableAt_polyInnerSum_coeff hc'Icc hd r₂ hr₂P).mul <|
    (differentiableAt_bilateralHurwitzCos (shiftU_complex_add_int_ne_zero hd hgcd hndvd)
      hnegP).comp P differentiableAt_id.neg

/-! ### 4. Special Values, Vanishing, and Removable-Singularity Analysis at `P = -1` -/

private lemma two_mul_add_ne_neg_one {k P : ℤ} {m : ℕ} (hadd : 2 * k + P = (m : ℤ)) :
    2 * (k : ℂ) + (P : ℂ) ≠ -1 := by
  have hC : 2 * (k : ℂ) + (P : ℂ) = (m : ℂ) := by exact_mod_cast hadd
  rw [hC]; intro h
  have hre : (m : ℝ) = -1 := by simpa using congrArg Complex.re h
  linarith [Nat.cast_nonneg (α := ℝ) m]

/-- Theorem 1.1 special value of the second term at `r₂ = 2 * k` and `2 * k + P = 0` (`P = -2 * k`):
`polyTermTwo n r₁ (2 * k) P = -riemannZeta (2 * k) * intSigma r₁ n`. -/
theorem polyTermTwo_of_add_eq_zero (n : ℤ) (r₁ : ℂ) {k P : ℤ} (hadd : 2 * k + P = 0) :
    polyTermTwo n r₁ (2 * (k : ℂ)) (P : ℂ) = -riemannZeta (2 * (k : ℂ)) * intSigma r₁ n := by
  have hPk : P = -(2 * k) := by omega
  subst hPk
  rw [polyTermTwo_intCast, evenDelta_of_dvd ⟨-k, by ring⟩,
    show (-1 : ℂ) ^ (-(2 * k)) = 1 by rw [zpow_neg, neg_one_zpow_two_mul, inv_one],
    show -((-(2 * k) : ℤ) : ℂ) = 2 * (k : ℂ) by push_cast; ring,
    show -(2 * (k : ℂ)) - ((-(2 * k) : ℤ) : ℂ) = -(2 * (k : ℂ)) + 2 * (k : ℂ) by push_cast; ring,
    mul_one, one_mul, Finset.mul_sum, intSigma_eq_sum_divisors, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
  have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
  have hval := gcdEulerProduct_mul_zeta_of_add_eq_zero hd_pos
    (s := -(2 * (k : ℂ))) (k := 2 * (k : ℂ)) (by ring)
  have hrearr :
      2 * riemannZeta (2 * (k : ℂ)) * riemannZeta (-(2 * (k : ℂ)) + 2 * (k : ℂ)) *
        ((d : ℂ) ^ (r₁ + ((-(2 * k) : ℤ) : ℂ)) *
          LSeries.gcdEulerProduct d (-(2 * (k : ℂ))) (2 * (k : ℂ))) =
      2 * riemannZeta (2 * (k : ℂ)) * (d : ℂ) ^ (r₁ + ((-(2 * k) : ℤ) : ℂ)) *
        (riemannZeta (-(2 * (k : ℂ)) + 2 * (k : ℂ)) *
          LSeries.gcdEulerProduct d (-(2 * (k : ℂ))) (2 * (k : ℂ))) := by ring
  have hpow : (d : ℂ) ^ (r₁ + ((-(2 * k) : ℤ) : ℂ)) * (d : ℂ) ^ (2 * (k : ℂ)) = (d : ℂ) ^ r₁ := by
    rw [← Complex.cpow_add _ _ hd_ne]; congr 1; push_cast; ring
  rw [hrearr, hval]
  linear_combination -riemannZeta (2 * (k : ℂ)) * hpow

/-- Theorem 1.1 special value of `polyTermTwoCos` at `r₂ = 2 * k` and `2 * k + P = 0`. -/
theorem polyTermTwoCos_of_add_eq_zero (n : ℤ) (r₁ : ℂ) {k P : ℤ} (hadd : 2 * k + P = 0) :
    polyTermTwoCos n r₁ (2 * (k : ℂ)) (P : ℂ) = -riemannZeta (2 * (k : ℂ)) * intSigma r₁ n := by
  rw [polyTermTwoCos_intCast_eq_polyTermTwo, polyTermTwo_of_add_eq_zero n r₁ hadd]

/-- Theorem 1.1 holomorphy and vanishing of `polyTermTwo` at `r₂ = 2 * k` and `2 * k + P = m`
(`0 < m`) away from the removable-singularity exception `P = -1`. -/
theorem polyTermTwo_of_add_pos (n : ℤ) (r₁ : ℂ) {k P : ℤ} {m : ℕ} (hm : 0 < m)
    (hadd : 2 * k + P = (m : ℤ)) (hP : P ≠ -1) :
    DifferentiableAt ℂ (fun w ↦ polyTermTwo n r₁ (2 * (k : ℂ)) w) (P : ℂ) ∧
      polyTermTwo n r₁ (2 * (k : ℂ)) (P : ℂ) = 0 := by
  refine ⟨differentiableAt_polyTermTwo_right n r₁ (2 * (k : ℂ))
    (fun h ↦ hP (by exact_mod_cast h)) (two_mul_add_ne_neg_one hadd), ?_⟩
  rw [polyTermTwo_intCast]
  rcases Nat.even_or_odd m with ⟨j, hj⟩ | ⟨j, hj⟩
  · have hj0 : 0 < j := by omega
    obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj0.ne'
    have hexp : -(2 * (k : ℂ)) - (P : ℂ) = -2 * ((l : ℂ) + 1) := by
      have hC : 2 * (k : ℂ) + (P : ℂ) = (m : ℂ) := by exact_mod_cast hadd
      have hmC : (m : ℂ) = 2 * ((l : ℂ) + 1) := by exact_mod_cast (by omega : m = 2 * (l + 1))
      linear_combination -hC - hmC
    rw [hexp, riemannZeta_neg_two_mul_nat_add_one l]; ring
  · have hodd : ¬ (2 : ℤ) ∣ P := by omega
    rw [evenDelta_of_not_dvd hodd]; ring

/-- Punctured-neighborhood vanishing of `polyTermTwo` at `r₂ = 2 * k`, `2 * k + P = m` (`0 < m`),
and `P ≠ -1`. -/
theorem tendsto_polyTermTwo_of_add_pos (n : ℤ) (r₁ : ℂ) {k P : ℤ} {m : ℕ} (hm : 0 < m)
    (hadd : 2 * k + P = (m : ℤ)) (hP : P ≠ -1) :
    Tendsto (fun w ↦ polyTermTwo n r₁ (2 * (k : ℂ)) w) (𝓝[≠] (P : ℂ)) (𝓝 0) := by
  obtain ⟨hdiff, hval⟩ := polyTermTwo_of_add_pos n r₁ hm hadd hP
  rw [← hval]
  exact hdiff.continuousAt.tendsto.mono_left nhdsWithin_le_nhds

/-- Theorem 1.1 holomorphy and vanishing of `polyTermTwoCos` at `r₂ = 2 * k`, `2 * k + P = m`
(`0 < m`), and `P ≠ -1`. -/
theorem polyTermTwoCos_of_add_pos (n : ℤ) (r₁ : ℂ) {k P : ℤ} {m : ℕ} (hm : 0 < m)
    (hadd : 2 * k + P = (m : ℤ)) (hP : P ≠ -1) :
    DifferentiableAt ℂ (fun w ↦ polyTermTwoCos n r₁ (2 * (k : ℂ)) w) (P : ℂ) ∧
      polyTermTwoCos n r₁ (2 * (k : ℂ)) (P : ℂ) = 0 :=
  ⟨differentiableAt_polyTermTwoCos_right n r₁ (2 * (k : ℂ))
      (fun h ↦ hP (by exact_mod_cast h)) (two_mul_add_ne_neg_one hadd),
    by rw [polyTermTwoCos_intCast_eq_polyTermTwo, (polyTermTwo_of_add_pos n r₁ hm hadd hP).2]⟩

private lemma tendsto_neg_nhdsNE_neg_one :
    Tendsto (fun w : ℂ ↦ -w) (𝓝[≠] (-1 : ℂ)) (𝓝[≠] (1 : ℂ)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, eventually_nhdsWithin_iff.mpr
    (.of_forall fun w (hw : w ≠ -1) h ↦
      hw (by have h1 : -w = 1 := Set.mem_singleton_iff.mp h; linear_combination -h1))⟩
  simpa using (continuous_neg.tendsto (-1 : ℂ)).mono_left nhdsWithin_le_nhds

private lemma tendsto_add_one_mul_riemannZeta_neg :
    Tendsto (fun w : ℂ ↦ (w + 1) * riemannZeta (-w)) (𝓝[≠] (-1 : ℂ)) (𝓝 (-1 : ℂ)) := by
  have h := (riemannZeta_residue_one.comp tendsto_neg_nhdsNE_neg_one).neg
  refine h.congr' (eventually_nhdsWithin_iff.mpr (.of_forall fun w _ ↦ ?_))
  dsimp only [Function.comp_def]; ring

private lemma tendsto_evenDeltaCont_mul_riemannZeta_neg :
    Tendsto (fun w : ℂ ↦ evenDeltaCont w * riemannZeta (-w)) (𝓝[≠] (-1 : ℂ))
      (𝓝 ((Real.pi : ℂ) * Complex.I)) := by
  have hexp_neg : Complex.exp ((Real.pi : ℂ) * Complex.I * (-1 : ℂ)) = -1 := by
    rw [mul_neg_one, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
  have hderiv : HasDerivAt (fun w : ℂ ↦ Complex.exp ((Real.pi : ℂ) * Complex.I * w))
      (-(Real.pi : ℂ) * Complex.I) (-1 : ℂ) := by
    have h := ((hasDerivAt_id (-1 : ℂ)).const_mul ((Real.pi : ℂ) * Complex.I)).cexp
    dsimp only [id] at h; rw [hexp_neg] at h
    exact h.congr_deriv (by ring)
  have hslope : Tendsto (fun w : ℂ ↦ evenDeltaCont w / (w + 1)) (𝓝[≠] (-1 : ℂ))
      (𝓝 (-(Real.pi : ℂ) * Complex.I)) := by
    refine hderiv.tendsto_slope.congr' (eventually_nhdsWithin_iff.mpr (.of_forall fun w _ ↦ ?_))
    dsimp only; rw [slope_def_field, hexp_neg, evenDeltaCont_def]; ring
  have hmul := hslope.mul tendsto_add_one_mul_riemannZeta_neg
  rw [show (-(Real.pi : ℂ) * Complex.I) * (-1 : ℂ) = (Real.pi : ℂ) * Complex.I by ring] at hmul
  refine hmul.congr' (eventually_nhdsWithin_iff.mpr (.of_forall fun w hw ↦ ?_))
  have hne : w + 1 ≠ 0 := fun h ↦ hw (show w = -1 by linear_combination h)
  dsimp only; field_simp [hne]

private lemma tendsto_evenDeltaCosCont_mul_riemannZeta_neg :
    Tendsto (fun w : ℂ ↦ evenDeltaCosCont w * riemannZeta (-w)) (𝓝[≠] (-1 : ℂ)) (𝓝 0) := by
  have hcos_neg : Complex.cos ((Real.pi : ℂ) * (-1 : ℂ)) = -1 := by
    rw [mul_neg_one, Complex.cos_neg, Complex.cos_pi]
  have hderiv : HasDerivAt (fun w : ℂ ↦ Complex.cos ((Real.pi : ℂ) * w)) 0 (-1 : ℂ) := by
    have h := ((hasDerivAt_id (-1 : ℂ)).const_mul (Real.pi : ℂ)).ccos
    dsimp only [id] at h; rw [mul_neg_one, Complex.sin_neg, Complex.sin_pi] at h
    exact h.congr_deriv (by ring)
  have hslope : Tendsto (fun w : ℂ ↦ evenDeltaCosCont w / (w + 1)) (𝓝[≠] (-1 : ℂ)) (𝓝 0) := by
    refine hderiv.tendsto_slope.congr' (eventually_nhdsWithin_iff.mpr (.of_forall fun w _ ↦ ?_))
    dsimp only; rw [slope_def_field, hcos_neg, evenDeltaCosCont_def]; ring
  have hmul := hslope.mul tendsto_add_one_mul_riemannZeta_neg
  rw [zero_mul] at hmul
  refine hmul.congr' (eventually_nhdsWithin_iff.mpr (.of_forall fun w hw ↦ ?_))
  have hne : w + 1 ≠ 0 := fun h ↦ hw (show w = -1 by linear_combination h)
  dsimp only; field_simp [hne]

/-- Removable-singularity vanishing of `polyTermTwoCos` along `𝓝[≠] (P : ℂ)` for all
`2 * k + P = m` with `0 < m` (including `P = -1`). -/
theorem tendsto_polyTermTwoCos_of_add_pos (n : ℤ) (r₁ : ℂ) {k P : ℤ} {m : ℕ} (hm : 0 < m)
    (hadd : 2 * k + P = (m : ℤ)) :
    Tendsto (fun w ↦ polyTermTwoCos n r₁ (2 * (k : ℂ)) w) (𝓝[≠] (P : ℂ)) (𝓝 0) := by
  by_cases hP : P = -1
  · subst hP
    have hne1 : -(2 * (k : ℂ)) - (-1 : ℂ) ≠ 1 := fun h ↦
      two_mul_add_ne_neg_one hadd (by push_cast; linear_combination -h)
    have hcos : Tendsto (fun w : ℂ ↦ Complex.cos ((Real.pi : ℂ) * w)) (𝓝[≠] (-1 : ℂ))
        (𝓝 (Complex.cos ((Real.pi : ℂ) * (-1 : ℂ)))) :=
      ((Complex.continuous_cos.comp (continuous_id'.const_mul _)).tendsto (-1 : ℂ)).mono_left
        nhdsWithin_le_nhds
    have hζ2 : Tendsto (fun w : ℂ ↦ riemannZeta (-(2 * (k : ℂ)) - w)) (𝓝[≠] (-1 : ℂ))
        (𝓝 (riemannZeta (-(2 * (k : ℂ)) - (-1 : ℂ)))) :=
      (((differentiableAt_riemannZeta hne1).comp (-1 : ℂ)
        ((differentiableAt_const _).sub differentiableAt_id)).continuousAt.tendsto).mono_left
        nhdsWithin_le_nhds
    have hsum : Tendsto (fun w : ℂ ↦
        ∑ d ∈ n.natAbs.divisors,
          (d : ℂ) ^ (r₁ + w) * LSeries.gcdEulerProduct d (-(2 * (k : ℂ))) (-w))
        (𝓝[≠] (-1 : ℂ))
        (𝓝 (∑ d ∈ n.natAbs.divisors,
          (d : ℂ) ^ (r₁ + (-1 : ℂ)) * LSeries.gcdEulerProduct d (-(2 * (k : ℂ))) (-(-1 : ℂ)))) :=
      ((differentiable_divisor_euler_sum_right n r₁ (2 * (k : ℂ))).continuous.tendsto
        (-1 : ℂ)).mono_left nhdsWithin_le_nhds
    have hprod := ((hcos.mul tendsto_evenDeltaCosCont_mul_riemannZeta_neg).mul hζ2).mul hsum
    simp only [mul_zero, zero_mul] at hprod
    rw [Int.cast_neg, Int.cast_one]
    refine hprod.congr' (eventually_nhdsWithin_iff.mpr (.of_forall fun w _ ↦ ?_))
    dsimp only; rw [polyTermTwoCos_def]; ring
  · obtain ⟨hdiff, hval⟩ := polyTermTwoCos_of_add_pos n r₁ hm hadd hP
    rw [← hval]
    exact hdiff.continuousAt.tendsto.mono_left nhdsWithin_le_nhds

private lemma complexHurwitzZeta_neg_one (a : ℂ) :
    HurwitzZeta.complexHurwitzZeta (-1 : ℂ) a = -1 / 2 * (a ^ 2 - a + 1 / 6) := by
  have h := HurwitzZeta.complexHurwitzZeta_neg_nat 1 a
  rw [Nat.cast_one] at h
  rw [h, Polynomial.bernoulli_def 2, Polynomial.map_sum, Polynomial.eval_finsetSum,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
  simp only [Polynomial.map_monomial, Polynomial.eval_monomial, map_mul, map_natCast,
    Algebra.algebraMap_eq_smul_one, Rat.smul_one_eq_cast, zero_add]
  rw [show 2 - 0 = 2 by decide, show 2 - 1 = 1 by decide, show 2 - 2 = 0 by decide,
    _root_.bernoulli_two, _root_.bernoulli_one, _root_.bernoulli_zero]
  norm_num; ring

private lemma riemannZeta_neg_one_val : riemannZeta (-1 : ℂ) = -1 / 12 := by
  rw [← HurwitzZeta.complexHurwitzZeta_one_right, complexHurwitzZeta_neg_one]; norm_num

private lemma complexHurwitzZeta_neg_one_half :
    HurwitzZeta.complexHurwitzZeta (-1 : ℂ) (1 / 2 : ℂ) = 1 / 24 := by
  rw [complexHurwitzZeta_neg_one]; norm_num

/-- Nonzero residue limit of `polyTermTwo` at `(n, r₂, P) = (1, 2, -1)` under the
`exp (π i P) + 1` continuation: for every `r₁ : ℂ`,
`polyTermTwo 1 r₁ 2 w → π * I / 12 ≠ 0` as `w → -1`. -/
theorem tendsto_polyTermTwo_one_two_neg_one (r₁ : ℂ) :
    Tendsto (fun w ↦ polyTermTwo 1 r₁ 2 w) (𝓝[≠] (-1 : ℂ))
      (𝓝 ((Real.pi : ℂ) * Complex.I / 12)) := by
  have hexp : Tendsto (fun w : ℂ ↦ Complex.exp ((Real.pi : ℂ) * Complex.I * w))
      (𝓝[≠] (-1 : ℂ)) (𝓝 (-1 : ℂ)) := by
    have hcont : Continuous (fun w : ℂ ↦ Complex.exp ((Real.pi : ℂ) * Complex.I * w)) :=
      (continuous_id'.const_mul _).cexp
    have hval : Complex.exp ((Real.pi : ℂ) * Complex.I * (-1 : ℂ)) = -1 := by
      rw [mul_neg_one, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
    have ht := (hcont.tendsto (-1 : ℂ)).mono_left (nhdsWithin_le_nhds (s := ({-1}ᶜ : Set ℂ)))
    rwa [hval] at ht
  have hζ2 : Tendsto (fun w : ℂ ↦ riemannZeta (-2 - w)) (𝓝[≠] (-1 : ℂ)) (𝓝 (-1 / 12 : ℂ)) := by
    have hd : DifferentiableAt ℂ (fun w ↦ riemannZeta (-2 - w)) (-1 : ℂ) :=
      (differentiableAt_riemannZeta (by norm_num : (-2 : ℂ) - (-1 : ℂ) ≠ 1)).comp (-1 : ℂ)
        ((differentiableAt_const (-2 : ℂ)).sub differentiableAt_id)
    have hval : riemannZeta (-2 - (-1 : ℂ)) = -1 / 12 := by
      rw [show (-2 : ℂ) - (-1 : ℂ) = -1 by norm_num, riemannZeta_neg_one_val]
    have ht := hd.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := ({-1}ᶜ : Set ℂ)))
    rwa [hval] at ht
  have hprod := (hexp.mul tendsto_evenDeltaCont_mul_riemannZeta_neg).mul hζ2
  rw [show (-1 : ℂ) * ((Real.pi : ℂ) * Complex.I) * (-1 / 12 : ℂ) =
      (Real.pi : ℂ) * Complex.I / 12 by ring] at hprod
  refine hprod.congr' (eventually_nhdsWithin_iff.mpr (.of_forall fun w _ ↦ ?_))
  dsimp only; rw [polyTermTwo_def]
  simp only [Int.natAbs_one, Nat.divisors_one, Finset.sum_singleton, Nat.cast_one, one_cpow,
    LSeries.gcdEulerProduct_one, mul_one]
  ring

/-- Nonvanishing of the Footnote 1 residue limit `π * I / 12` at `P = -1`. -/
theorem pi_mul_I_div_twelve_ne_zero : (Real.pi : ℂ) * Complex.I / 12 ≠ 0 := by
  intro h
  rcases mul_eq_zero.mp (by linear_combination 12 * h : (Real.pi : ℂ) * Complex.I = 0) with hpi | hI
  · exact Real.pi_ne_zero (Complex.ofReal_eq_zero.mp hpi)
  · exact Complex.I_ne_zero hI

/-- Evaluation at `P = 1` of `1 + exp (2 π i P)`: `1 + Complex.exp (2 * π * I * 1) = 2`. -/
theorem one_add_exp_two_pi_mul_I_one :
    1 + Complex.exp (2 * (Real.pi : ℂ) * Complex.I * 1) = 2 := by
  rw [mul_one, Complex.exp_two_pi_mul_I]; norm_num

/-- At `P = 1`, `1 + exp (2 π i P) ≠ 0`. -/
theorem one_add_exp_two_pi_mul_I_one_ne_zero :
    1 + Complex.exp (2 * (Real.pi : ℂ) * Complex.I * 1) ≠ 0 := by
  rw [one_add_exp_two_pi_mul_I_one]; norm_num

/-- At `P = 1`, `1 + exp (2 π i P) ≠ 2 * evenDelta 1` (since `2 * evenDelta 1 = 0`). -/
theorem one_add_exp_two_pi_mul_I_one_ne_two_mul_evenDelta :
    1 + Complex.exp (2 * (Real.pi : ℂ) * Complex.I * 1) ≠ 2 * evenDelta 1 := by
  rw [one_add_exp_two_pi_mul_I_one, evenDelta_of_not_dvd (by decide)]; norm_num

private lemma sum_filter_Icc_eq_zero_of_pair {n : ℤ} {d : ℕ} (hndvd : ¬ (d : ℤ) ∣ n)
    {F : ℕ → ℂ}
    (hpair : ∀ c' ∈ (Finset.Icc 1 d).filter (fun c' ↦ (Nat.gcd c' d : ℤ) ∣ n),
      F (d - c') = -F c') :
    (∑ c' ∈ (Finset.Icc 1 d).filter (fun c' ↦ (Nat.gcd c' d : ℤ) ∣ n), F c') = 0 := by
  set S := (Finset.Icc 1 d).filter (fun c' ↦ (Nat.gcd c' d : ℤ) ∣ n)
  have hmem : ∀ c' ∈ S, d - c' ∈ S := fun c' hc' ↦ by
    obtain ⟨hc'Icc, hgcd⟩ := Finset.mem_filter.mp hc'
    obtain ⟨hc1, hcd⟩ := Finset.mem_Icc.mp hc'Icc
    have hlt : c' < d := lt_of_le_of_ne hcd fun heq ↦ by
      rw [heq, Nat.gcd_self] at hgcd; exact hndvd hgcd
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by rwa [Nat.gcd_self_sub_left hcd]⟩
  have hinv : (∑ c' ∈ S, F (d - c')) = ∑ c' ∈ S, F c' := by
    refine Finset.sum_bij (fun c' _ ↦ d - c') (fun c' hc' ↦ hmem c' hc')
      (fun a ha b hb h ↦ ?_) (fun c' hc' ↦ ⟨d - c', hmem c' hc', ?_⟩) (fun _ _ ↦ rfl)
    · have ha_le : a ≤ d := (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).2
      have hb_le : b ≤ d := (Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1).2
      omega
    · have hc_le : c' ≤ d := (Finset.mem_Icc.mp (Finset.mem_filter.mp hc').1).2
      omega
  have htwo : 2 * (∑ c' ∈ S, F c') = 0 := by
    calc 2 * (∑ c' ∈ S, F c')
        = (∑ c' ∈ S, F c') + ∑ c' ∈ S, F (d - c') := by rw [hinv]; ring
      _ = ∑ c' ∈ S, (F c' + F (d - c')) := Finset.sum_add_distrib.symm
      _ = ∑ c' ∈ S, 0 := Finset.sum_congr rfl fun c' hc' ↦ by rw [hpair c' hc', add_neg_cancel]
      _ = 0 := Finset.sum_const_zero
  exact (mul_eq_zero.mp htwo).resolve_left two_ne_zero

/-- Theorem 1.1 holomorphy and vanishing of `polyInnerSum` for `d ≠ 0`, `¬ (d : ℤ) ∣ n`,
`r₂ = 2 * k`, `2 * k + P = m` (`m : ℕ`), and `P ≠ -1`. -/
theorem polyInnerSum_eq_zero {n : ℤ} {d : ℕ} (hd : d ≠ 0) (hndvd : ¬ (d : ℤ) ∣ n)
    {k P : ℤ} {m : ℕ} (hadd : 2 * k + P = (m : ℤ)) (hP : P ≠ -1) :
    DifferentiableAt ℂ (fun w ↦ polyInnerSum n d (2 * (k : ℂ)) w) (P : ℂ) ∧
      polyInnerSum n d (2 * (k : ℂ)) (P : ℂ) = 0 := by
  refine ⟨differentiableAt_polyInnerSum hd hndvd (2 * (k : ℂ))
    (fun h ↦ hP (by exact_mod_cast h)) (two_mul_add_ne_neg_one hadd), ?_⟩
  rw [polyInnerSum_def]
  refine sum_filter_Icc_eq_zero_of_pair hndvd fun c' hc' ↦ ?_
  obtain ⟨hc'Icc, hgcd⟩ := Finset.mem_filter.mp hc'
  have hcd : c' ≤ d := (Finset.mem_Icc.mp hc'Icc).2
  have hdiv : (((d - c' : ℕ) : ℂ) / (d : ℂ)) = 1 - ((c' : ℕ) : ℂ) / (d : ℂ) := by
    rw [Nat.cast_sub hcd, sub_div, div_self (Nat.cast_ne_zero.mpr hd)]
  have hexp : -(2 * (k : ℂ)) - (P : ℂ) = ((-(m : ℤ) : ℤ) : ℂ) := by
    have hC : 2 * (k : ℂ) + (P : ℂ) = (m : ℂ) := by exact_mod_cast hadd
    push_cast; linear_combination -hC
  have hnegP : -(P : ℂ) = ((-P : ℤ) : ℂ) := by push_cast; rfl
  obtain ⟨j, hj⟩ := shiftU_sub_self_add_int hcd hd hgcd
  have hu_cast : ((shiftU n (d - c') d : ℝ) : ℂ) = -((shiftU n c' d : ℝ) : ℂ) + (j : ℂ) := by
    rw [hj, Complex.ofReal_add, Complex.ofReal_neg, Complex.ofReal_intCast]
  have ha := shiftU_complex_add_int_ne_zero hd hgcd hndvd
  have hna : ∀ l : ℤ, (l : ℂ) + (-((shiftU n c' d : ℝ) : ℂ)) ≠ 0 :=
    fun l h ↦ ha (-l) (by push_cast; linear_combination -h)
  have hb : bilateralHurwitz ((-P : ℤ) : ℂ) ((shiftU n (d - c') d : ℝ) : ℂ) =
      (-1 : ℂ) ^ (-P) * bilateralHurwitz ((-P : ℤ) : ℂ) ((shiftU n c' d : ℝ) : ℂ) := by
    rw [hu_cast, (bilateralHurwitz_intCast_add_intCast hna (by omega : -P ≠ 1) j).2,
      (bilateralHurwitz_intCast_neg ha (by omega : -P ≠ 1)).2]
  have hsign : (-1 : ℂ) ^ (-(m : ℤ) + 1) * (-1 : ℂ) ^ (-P) = -1 := by
    rw [← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0),
      show -(m : ℤ) + 1 + -P = 2 * (-(k + P)) + 1 by omega,
      neg_one_zpow_add_one, neg_one_zpow_two_mul]
  rw [hdiv, Nat.gcd_self_sub_left hcd, hexp,
    complexHurwitzZeta_one_sub_of_nonpos (s := -(m : ℤ)) (by omega), hnegP, hb]
  linear_combination (HurwitzZeta.complexHurwitzZeta ((-(m : ℤ) : ℤ) : ℂ)
    (((c' : ℕ) : ℂ) / (d : ℂ)) / ((Nat.gcd c' d : ℕ) : ℂ) ^ (P : ℂ) *
    bilateralHurwitz ((-P : ℤ) : ℂ) ((shiftU n c' d : ℝ) : ℂ)) * hsign

/-- Punctured-neighborhood vanishing of `polyInnerSum` at `r₂ = 2 * k`, `2 * k + P = m` (`m : ℕ`),
and `P ≠ -1`. -/
theorem tendsto_polyInnerSum_eq_zero {n : ℤ} {d : ℕ} (hd : d ≠ 0) (hndvd : ¬ (d : ℤ) ∣ n)
    {k P : ℤ} {m : ℕ} (hadd : 2 * k + P = (m : ℤ)) (hP : P ≠ -1) :
    Tendsto (fun w ↦ polyInnerSum n d (2 * (k : ℂ)) w) (𝓝[≠] (P : ℂ)) (𝓝 0) := by
  obtain ⟨hdiff, hval⟩ := polyInnerSum_eq_zero hd hndvd hadd hP
  rw [← hval]
  exact hdiff.continuousAt.tendsto.mono_left nhdsWithin_le_nhds

private lemma shiftU_sub_self_eq_half_of_eq_half {n : ℤ} {c' d : ℕ} (hc' : c' ≤ d) (hd : d ≠ 0)
    (hgcd : (Nat.gcd c' d : ℤ) ∣ n) (hu : shiftU n c' d = 1 / 2) :
    shiftU n (d - c') d = 1 / 2 := by
  obtain ⟨j, hj⟩ := shiftU_sub_self_add_int hc' hd hgcd
  have hmem := shiftU_mem_Ioc hd (by rwa [Nat.gcd_self_sub_left hc'] : (Nat.gcd (d - c') d : ℤ) ∣ n)
  rw [hj, hu] at hmem
  have hj_gt : (0 : ℤ) < j := Int.cast_lt (R := ℝ) |>.mp (by push_cast; linarith [hmem.1])
  have hj_le : j ≤ (1 : ℤ) := Int.cast_le (R := ℝ) |>.mp (by push_cast; linarith [hmem.2])
  have hj1 : j = 1 := by omega
  rw [hj, hu, hj1, Int.cast_one]; norm_num

private lemma tendsto_sum_finset {ι : Type*} (S : Finset ι)
    {f : ι → ℂ → ℂ} {L : ι → ℂ} {l : Filter ℂ}
    (hf : ∀ i ∈ S, Tendsto (f i) l (𝓝 (L i))) :
    Tendsto (fun w ↦ ∑ i ∈ S, f i w) l (𝓝 (∑ i ∈ S, L i)) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Removable-singularity vanishing of `polyInnerSumCos` along `𝓝[≠] (P : ℂ)` for all
`2 * k + P = m` (`m : ℕ`), including `P = -1`. -/
theorem tendsto_polyInnerSumCos_eq_zero {n : ℤ} {d : ℕ} (hd : d ≠ 0) (hndvd : ¬ (d : ℤ) ∣ n)
    {k P : ℤ} {m : ℕ} (hadd : 2 * k + P = (m : ℤ)) :
    Tendsto (fun w ↦ polyInnerSumCos n d (2 * (k : ℂ)) w) (𝓝[≠] (P : ℂ)) (𝓝 0) := by
  by_cases hP : P = -1
  · subst hP
    rw [Int.cast_neg, Int.cast_one]
    set S := (Finset.Icc 1 d).filter (fun c' ↦ (Nat.gcd c' d : ℤ) ∣ n)
    let A : ℕ → ℂ := fun c' ↦
      HurwitzZeta.complexHurwitzZeta (-(2 * (k : ℂ)) - (-1 : ℂ)) (((c' : ℕ) : ℂ) / (d : ℂ)) /
        ((Nat.gcd c' d : ℕ) : ℂ) ^ (-1 : ℂ)
    let L : ℕ → ℂ := fun c' ↦
      limUnder (𝓝[≠] (1 : ℂ)) (fun w ↦ bilateralHurwitzCos w ((shiftU n c' d : ℝ) : ℂ))
    have hhr₂P : 2 * (k : ℂ) + (-1 : ℂ) ≠ -1 := by
      simpa using two_mul_add_ne_neg_one hadd
    have hterm : ∀ c' ∈ S,
        Tendsto (fun w ↦
          (HurwitzZeta.complexHurwitzZeta (-(2 * (k : ℂ)) - w) (((c' : ℕ) : ℂ) / (d : ℂ)) /
            ((Nat.gcd c' d : ℕ) : ℂ) ^ w) *
            bilateralHurwitzCos (-w) ((shiftU n c' d : ℝ) : ℂ))
          (𝓝[≠] (-1 : ℂ)) (𝓝 (A c' * L c')) := fun c' hc' ↦ by
      obtain ⟨hc'Icc, hgcd⟩ := Finset.mem_filter.mp hc'
      have hA : Tendsto (fun w ↦
            HurwitzZeta.complexHurwitzZeta (-(2 * (k : ℂ)) - w) (((c' : ℕ) : ℂ) / (d : ℂ)) /
              ((Nat.gcd c' d : ℕ) : ℂ) ^ w)
          (𝓝[≠] (-1 : ℂ)) (𝓝 (A c')) :=
        (differentiableAt_polyInnerSum_coeff hc'Icc hd (2 * (k : ℂ))
          hhr₂P).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have hL := (tendsto_limUnder_bilateralHurwitzCos_one
        (shiftU_complex_add_int_ne_zero hd hgcd hndvd)).comp tendsto_neg_nhdsNE_neg_one
      exact hA.mul hL
    have hsum_lim : Tendsto (fun w ↦ polyInnerSumCos n d (2 * (k : ℂ)) w)
        (𝓝[≠] (-1 : ℂ)) (𝓝 (∑ c' ∈ S, A c' * L c')) := by
      simpa only [polyInnerSumCos_def] using tendsto_sum_finset S hterm
    have hsum_zero : (∑ c' ∈ S, A c' * L c') = 0 := by
      refine sum_filter_Icc_eq_zero_of_pair hndvd fun c' hc' ↦ ?_
      obtain ⟨hc'Icc, hgcd⟩ := Finset.mem_filter.mp hc'
      have hcd : c' ≤ d := (Finset.mem_Icc.mp hc'Icc).2
      have hdiv : (((d - c' : ℕ) : ℂ) / (d : ℂ)) = 1 - ((c' : ℕ) : ℂ) / (d : ℂ) := by
        rw [Nat.cast_sub hcd, sub_div, div_self (Nat.cast_ne_zero.mpr hd)]
      have hexp : -(2 * (k : ℂ)) - (-1 : ℂ) = ((-(m : ℤ) : ℤ) : ℂ) := by
        have hC : 2 * (k : ℂ) + (-1 : ℂ) = (m : ℂ) := by exact_mod_cast hadd
        push_cast; linear_combination -hC
      have hA_eq : A (d - c') = A c' := by
        dsimp only [A]
        rw [hdiv, Nat.gcd_self_sub_left hcd, hexp,
          complexHurwitzZeta_one_sub_of_nonpos (s := -(m : ℤ)) (by omega),
          show -(m : ℤ) + 1 = 2 * (1 - k) by omega, neg_one_zpow_two_mul, one_mul]
      have hL_eq : L (d - c') = -L c' := by
        by_cases hu : shiftU n c' d = 1 / 2
        · have h12 : ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by norm_num
          have hL0 : L c' = 0 := by
            dsimp only [L]; rw [hu, h12]
            exact tendsto_bilateralHurwitzCos_half_nhdsNE_one.limUnder_eq
          have hL0' : L (d - c') = 0 := by
            dsimp only [L]; rw [shiftU_sub_self_eq_half_of_eq_half hcd hd hgcd hu, h12]
            exact tendsto_bilateralHurwitzCos_half_nhdsNE_one.limUnder_eq
          rw [hL0, hL0', neg_zero]
        · dsimp only [L]
          rw [shiftU_sub_self_of_ne_half hcd hd hgcd hu, Complex.ofReal_neg,
            limUnder_bilateralHurwitzCos_one_neg (shiftU_complex_add_int_ne_zero hd hgcd hndvd),
            zpow_one, neg_one_mul]
      rw [hA_eq, hL_eq]; ring
    rwa [hsum_zero] at hsum_lim
  · have hP' : (P : ℂ) ≠ -1 := fun h ↦ hP (by exact_mod_cast h)
    have hcont := (differentiableAt_polyInnerSumCos hd hndvd (2 * (k : ℂ)) hP'
      (two_mul_add_ne_neg_one hadd)).continuousAt
    rw [← (polyInnerSum_eq_zero hd hndvd hadd hP).2, ← polyInnerSumCos_intCast_eq_polyInnerSum]
    exact hcont.tendsto.mono_left nhdsWithin_le_nhds

/-- Nonzero residue limit of `polyInnerSum` at `(n, d, r₂, P) = (1, 2, 2, -1)` under
`bilateralHurwitz`: `polyInnerSum 1 2 2 w → -π * I / 24 ≠ 0` as `w → -1`. -/
theorem tendsto_polyInnerSum_one_two_two_neg_one :
    Tendsto (fun w ↦ polyInnerSum 1 2 2 w) (𝓝[≠] (-1 : ℂ))
      (𝓝 (-(Real.pi : ℂ) * Complex.I / 24)) := by
  have hfilt : (Finset.Icc 1 2).filter (fun c' ↦ (Nat.gcd c' 2 : ℤ) ∣ 1) = {1} := by decide
  have hζ : Tendsto (fun w : ℂ ↦ HurwitzZeta.complexHurwitzZeta (-2 - w) (1 / 2 : ℂ))
      (𝓝[≠] (-1 : ℂ)) (𝓝 (1 / 24 : ℂ)) := by
    have hd : DifferentiableAt ℂ (fun w ↦ HurwitzZeta.complexHurwitzZeta (-2 - w) (1 / 2 : ℂ))
        (-1 : ℂ) :=
      (HurwitzZeta.differentiableAt_complexHurwitzZeta_of_re_pos (by norm_num)
        (by norm_num : (-2 : ℂ) - (-1 : ℂ) ≠ 1)).comp (-1 : ℂ)
        ((differentiableAt_const (-2 : ℂ)).sub differentiableAt_id)
    have hval : HurwitzZeta.complexHurwitzZeta (-2 - (-1 : ℂ)) (1 / 2 : ℂ) = 1 / 24 := by
      rw [show (-2 : ℂ) - (-1 : ℂ) = -1 by norm_num, complexHurwitzZeta_neg_one_half]
    have ht := hd.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := ({-1}ᶜ : Set ℂ)))
    rwa [hval] at ht
  have hbil : Tendsto (fun w : ℂ ↦ bilateralHurwitz (-w) (1 / 2 : ℂ))
      (𝓝[≠] (-1 : ℂ)) (𝓝 (-(Real.pi : ℂ) * Complex.I)) :=
    tendsto_bilateralHurwitz_half_nhdsNE_one.comp tendsto_neg_nhdsNE_neg_one
  have hprod := hζ.mul hbil
  rw [show (1 / 24 : ℂ) * (-(Real.pi : ℂ) * Complex.I) =
      -(Real.pi : ℂ) * Complex.I / 24 by ring] at hprod
  refine hprod.congr' (eventually_nhdsWithin_iff.mpr (.of_forall fun w _ ↦ ?_))
  dsimp only; rw [polyInnerSum_def, hfilt, Finset.sum_singleton, shiftU_one_one_two]
  simp only [Nat.cast_one, Nat.cast_ofNat, Nat.gcd_one_left, one_cpow, div_one]
  rw [show ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) by norm_num]

/-- Nonvanishing of the `polyInnerSum` residue limit `-π * I / 24` at `(1, 2, 2, -1)`. -/
theorem neg_pi_mul_I_div_twentyfour_ne_zero : -(Real.pi : ℂ) * Complex.I / 24 ≠ 0 := by
  intro h
  rcases mul_eq_zero.mp (by linear_combination -24 * h : (Real.pi : ℂ) * Complex.I = 0) with
    hpi | hI
  · exact Real.pi_ne_zero (Complex.ofReal_eq_zero.mp hpi)
  · exact Complex.I_ne_zero hI

end Papers.arxiv_2307_03144
