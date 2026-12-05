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

import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues

/-!
# Logarithmic Shifted Convolution Sums (`arXiv:2307.03144`, Lemma 3.2 & Theorem 1.2)

Formalization of the exact summation identities of Lemma 3.2 (`Draft3.tex`, Section 3.2,
`\label{lemma:ldn_is_equal_to_something_log}`) and Theorem 1.2 (`Draft3.tex`, Sections 1.1 and 3.2,
`\label{thm:final_exact_result2}`, `\eqref{eq:target_sum2}`) of Ksenia Fedosova and Kim
Klinger-Logan, *"Shifted convolution sums motivated by string theory"* (`arXiv:2307.03144`):

1. **Lemma 3.2**: absolute summability and exact evaluation of the logarithmic Diophantine series
   for both $d \mid n$ and $d \nmid n$, together with the counterexample at $(2, 2, -1, -2)$ for
   the printed $+\partial/\partial t_2$ sign.
2. **Theorem 1.2 exact identity**: unconditional absolute summability of the shifted convolution
   series and both off-divisor sums over $d \nmid n$, the exact 5-term identity, and the
   counterexample at $(2, -2, -1, -2)$ for the printed $+\partial/\partial t_2$ sign.

Meromorphic continuations, special values (Cases 1–3), and fourth- and fifth-term inner-sum
vanishing for Theorem 1.2 are proved in `Papers.«arxiv-2307.03144».LogarithmicContinuation`.

## Main declarations

- `Papers.«arxiv-2307.03144».gcdDirichletLogDiff`
- `Papers.«arxiv-2307.03144».summable_pnat_cpow_mul_scaleV_zpow_log_mul_tsum`,
  `Papers.«arxiv-2307.03144».summable_pnat_cpow_mul_diophantineSum_zpow_log`
- `Papers.«arxiv-2307.03144».tsum_pnat_cpow_mul_diophantineSum_zpow_log_of_dvd`,
  `Papers.«arxiv-2307.03144».tsum_pnat_cpow_mul_diophantineSum_zpow_log_of_not_dvd`,
  `Papers.«arxiv-2307.03144».tsum_pnat_cpow_mul_diophantineSum_zpow_log_ne_printed_add_sign`
- `Papers.«arxiv-2307.03144».summable_shiftedConv_zpow_log`,
  `Papers.«arxiv-2307.03144».summable_logOffDivisorScaleTerm`,
  `Papers.«arxiv-2307.03144».summable_logOffDivisorHurwitzTerm`
- `Papers.«arxiv-2307.03144».shiftedConv_zpow_log_eq`,
  `Papers.«arxiv-2307.03144».shiftedConv_zpow_log_ne_printed_add_sign`

## Source correspondence

- `Draft3.tex` (`arXiv:2307.03144`), Section 3.2:
  - Lemma 3.2 (`\label{lemma:ldn_is_equal_to_something_log}`,
    `\eqref{eq:sum_over_c_of_bc_logarithm}`, `\eqref{eq:sums_with_log_d_divides_n_part}`):
    `summable_pnat_cpow_mul_diophantineSum_zpow_log`,
    `tsum_pnat_cpow_mul_diophantineSum_zpow_log_of_dvd`,
    `tsum_pnat_cpow_mul_diophantineSum_zpow_log_of_not_dvd`.
- `Draft3.tex` (`arXiv:2307.03144`), Section 1.1 & Section 3.2:
  - Theorem 1.2 (`\label{thm:final_exact_result2}`, `\eqref{eq:target_sum2}`):
    `summable_shiftedConv_zpow_log`, `summable_logOffDivisorScaleTerm`,
    `summable_logOffDivisorHurwitzTerm`, `shiftedConv_zpow_log_eq`.
-/

public section

namespace Papers.arxiv_2307_03144

open Complex Real Set Filter Finset ArithmeticFunction

/-! ### Private Analytic and Arithmetic Helpers -/

private lemma neg_one_zpow_sq (P : ℤ) : ((-1 : ℂ) ^ P) ^ 2 = 1 := by
  rw [sq, ← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), show P + P = 2 * P by ring, zpow_mul, zpow_two]
  norm_num

private lemma neg_one_zpow_mul_succ (P : ℤ) : (-1 : ℂ) ^ P * (-1 : ℂ) ^ (P + 1) = -1 := by
  rw [zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_one, ← mul_assoc, ← sq, neg_one_zpow_sq,
    one_mul]

private lemma summable_ite_of_summable {α : Type*} {p : α → Prop} [DecidablePred p]
    {f : α → ℂ} (hf : Summable f) : Summable (fun a ↦ if p a then f a else 0) :=
  ((summable_subtype_iff_indicator (s := {a | p a})).mp (hf.subtype _)).congr
    fun a ↦ Set.indicator_apply {a | p a} f a

private lemma summable_prod_mul_pnat {f g : ℕ+ → ℝ} (hf0 : ∀ c, 0 ≤ f c) (hg0 : ∀ b, 0 ≤ g b)
    (hf : Summable f) (hg : Summable g) : Summable (fun x : ℕ+ × ℕ+ ↦ f x.1 * g x.2) :=
  (summable_prod_of_nonneg (f := fun x : ℕ+ × ℕ+ ↦ f x.1 * g x.2)
    fun x ↦ mul_nonneg (hf0 x.1) (hg0 x.2)).mpr
    ⟨fun c ↦ hg.mul_left (f c), (hf.mul_right (∑' b : ℕ+, g b)).congr fun _ ↦ tsum_mul_left.symm⟩

private lemma summable_pnat_cpow_of_re_lt_neg_one {r : ℂ} (hr : r.re < -1) :
    Summable (fun k : ℕ+ ↦ ((k : ℕ) : ℂ) ^ r) :=
  (LSeries.summable_cpow_mul_gcd_cpow (d := 1) one_ne_zero hr 0).congr fun _ ↦ by simp

private lemma summable_pnat_rpow_of_lt_neg_one {α : ℝ} (hα : α < -1) :
    Summable (fun k : ℕ+ ↦ ((k : ℕ) : ℝ) ^ α) := by
  have h1 : Summable (fun n : ℕ ↦ (n : ℝ) ^ α) := by
    simpa [Real.rpow_neg (Nat.cast_nonneg _)] using
      (Real.summable_nat_rpow_inv.mpr (by linarith : 1 < -α))
  exact (summable_pnat_iff_summable_nat.mpr h1).congr fun _ ↦ rfl

private lemma summable_pnat_rpow_mul_log_of_lt_neg_one {α : ℝ} (hα : α < -1) :
    Summable (fun k : ℕ+ ↦ ((k : ℕ) : ℝ) ^ α * Real.log (k : ℕ)) := by
  refine (LSeries.summable_cpow_mul_gcd_cpow_mul_log_left (d := 1) one_ne_zero (t₁ := (α : ℂ))
    (by simpa using hα) 0).norm.congr fun k ↦ ?_
  rw [cpow_zero, mul_one, norm_mul, ← Complex.ofReal_natCast,
    Complex.norm_cpow_eq_rpow_re_of_pos (Nat.cast_pos.mpr k.pos), Complex.ofReal_re,
    Complex.norm_real, Real.norm_of_nonneg (Real.log_nonneg (by exact_mod_cast k.pos))]

private lemma summable_pnat_cpow_mul_dvdDelta {n : ℤ} (hn : n ≠ 0) (ν : ℂ) :
    Summable (fun c : ℕ+ ↦ ((c : ℕ) : ℂ) ^ ν * dvdDelta (c : ℕ) n) :=
  (summable_pnat_cpow_dvd hn ν).congr fun c ↦ by
    by_cases h : ((c : ℕ) : ℤ) ∣ n <;> simp [dvdDelta_def, h]

private lemma tsum_pnat_cpow_eq_riemannZeta {r : ℂ} (hr : r.re < -1) :
    (∑' k : ℕ+, ((k : ℕ) : ℂ) ^ r) = riemannZeta (-r) := by
  simpa using LSeries.tsum_cpow_mul_gcd_cpow (d := 1) one_ne_zero hr 0

private lemma riemannZeta_two_ne_zero : riemannZeta 2 ≠ 0 := by
  rw [riemannZeta_two]
  exact div_ne_zero (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) (by norm_num)

private lemma tsum_int_of_pnat_neg_mul {f : ℤ → ℂ} {Q : ℤ} (hf0 : f 0 = 0)
    (hneg : ∀ n : ℕ, f (-((n + 1 : ℕ) : ℤ)) = (-1 : ℂ) ^ Q * f ((n + 1 : ℕ) : ℤ))
    (hsum : Summable (fun k : ℕ+ ↦ f (k : ℕ))) :
    (∑' m : ℤ, f m) = 2 * evenDelta Q * ∑' k : ℕ+, f (k : ℕ) := by
  have hnat : HasSum (fun n : ℕ ↦ f (n : ℤ)) (∑' k : ℕ+, f (k : ℕ)) := by
    rw [tsum_pnat_eq_tsum_of_eq_zero (f := fun n : ℕ ↦ f (n : ℤ)) (by simpa using hf0)]
    exact ((summable_pnat_iff_summable_nat (f := fun n : ℕ ↦ f (n : ℤ))).mp hsum).hasSum
  have hneg_sum : HasSum (fun n : ℕ ↦ f (-((n : ℤ) + 1))) ((-1 : ℂ) ^ Q * ∑' k : ℕ+, f (k : ℕ)) :=
    (((hasSum_pnat_iff_hasSum_succ (f := fun n : ℕ ↦ f (n : ℤ))).mp hsum.hasSum).mul_left
      ((-1 : ℂ) ^ Q)).congr_fun fun n ↦ by
      rw [show -((n : ℤ) + 1) = -((n + 1 : ℕ) : ℤ) by push_cast; ring, hneg]
  rw [(HasSum.of_nat_of_neg_add_one hnat hneg_sum).tsum_eq]
  linear_combination (∑' k : ℕ+, f (k : ℕ)) * one_add_neg_one_zpow_eq_two_mul_evenDelta Q

private lemma tsum_pnat_zpow_mul_log_eq_neg_deriv_riemannZeta {Q : ℤ} (hQ : Q ≤ -2) :
    (∑' k : ℕ+, ((k : ℕ) : ℂ) ^ Q * (Real.log (k : ℕ) : ℂ)) = -deriv riemannZeta (-(Q : ℂ)) := by
  have hs : 1 < (-(Q : ℂ)).re := by
    rw [Complex.neg_re, Complex.intCast_re]; exact_mod_cast (by omega : (1 : ℤ) < -Q)
  have ha1 : ∀ n : ℕ, (n : ℂ) + 1 ≠ 0 := fun n h ↦ by
    have hre : ((n : ℂ) + 1).re = 0 := by rw [h, zero_re]
    simp only [add_re, natCast_re, one_re] at hre; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hd := HurwitzZeta.deriv_complexHurwitzZeta_of_one_lt_re ha1 hs
  rw [show (fun w ↦ HurwitzZeta.complexHurwitzZeta w 1) = riemannZeta from
    funext HurwitzZeta.complexHurwitzZeta_one_right] at hd
  rw [hd, neg_neg, tsum_pnat_eq_tsum_succ (f := fun k : ℕ ↦ (k : ℂ) ^ Q * (Real.log k : ℂ))]
  exact tsum_congr fun n ↦ by
    rw [neg_neg, cpow_intCast, show (n : ℂ) + 1 = ((n + 1 : ℕ) : ℂ) by push_cast; rfl,
      Complex.natCast_log]

private lemma tsum_int_zpow_eq_two_mul_evenDelta_mul_zeta {Q : ℤ} (hQ : Q ≤ -2) :
    (∑' m : ℤ, ((m : ℝ) : ℂ) ^ Q) = 2 * evenDelta Q * riemannZeta (-(Q : ℂ)) := by
  have hQre : ((Q : ℂ)).re < -1 := by
    rw [Complex.intCast_re]; exact_mod_cast (by omega : Q < -1)
  have hsum : Summable (fun k : ℕ+ ↦ ((((k : ℕ) : ℤ) : ℝ) : ℂ) ^ Q) :=
    (summable_pnat_cpow_of_re_lt_neg_one hQre).congr fun _ ↦ by simp [cpow_intCast]
  rw [tsum_int_of_pnat_neg_mul (Q := Q) (by simp [zero_zpow Q (by omega : Q ≠ 0)])
    (fun n ↦ by
      rw [Int.cast_neg, Complex.ofReal_neg, show -((((n + 1 : ℕ) : ℤ) : ℝ) : ℂ) =
        (-1 : ℂ) * ((((n + 1 : ℕ) : ℤ) : ℝ) : ℂ) by ring, mul_zpow]) hsum]
  congr 1; rw [← tsum_pnat_cpow_eq_riemannZeta hQre]
  exact tsum_congr fun _ ↦ by simp [cpow_intCast]

private lemma tsum_int_zpow_mul_log_eq_neg_two_mul_evenDelta_mul_deriv_zeta {Q : ℤ} (hQ : Q ≤ -2) :
    (∑' m : ℤ, ((m : ℝ) : ℂ) ^ Q * (Real.log |(m : ℝ)| : ℂ)) =
      -2 * evenDelta Q * deriv riemannZeta (-(Q : ℂ)) := by
  have hQre : ((Q : ℂ)).re < -1 := by
    rw [Complex.intCast_re]; exact_mod_cast (by omega : Q < -1)
  have hsum : Summable (fun k : ℕ+ ↦
      ((((k : ℕ) : ℤ) : ℝ) : ℂ) ^ Q * (Real.log |(((k : ℕ) : ℤ) : ℝ)| : ℂ)) :=
    (LSeries.summable_cpow_mul_gcd_cpow_mul_log_left (d := 1) one_ne_zero hQre 0).congr fun _ ↦ by
      simp [cpow_intCast]
  rw [tsum_int_of_pnat_neg_mul (Q := Q) (by simp)
    (fun n ↦ by
      rw [Int.cast_neg, abs_neg, Complex.ofReal_neg, show -((((n + 1 : ℕ) : ℤ) : ℝ) : ℂ) =
        (-1 : ℂ) * ((((n + 1 : ℕ) : ℤ) : ℝ) : ℂ) by ring, mul_zpow, mul_assoc]) hsum]
  have hts : (∑' k : ℕ+, ((((k : ℕ) : ℤ) : ℝ) : ℂ) ^ Q * (Real.log |(((k : ℕ) : ℤ) : ℝ)| : ℂ)) =
      -deriv riemannZeta (-(Q : ℂ)) := by
    rw [← tsum_pnat_zpow_mul_log_eq_neg_deriv_riemannZeta hQ]; exact tsum_congr fun _ ↦ by simp
  rw [hts]; ring

private lemma zpow_mul_log_scale_split {Q : ℤ} (hQ : Q ≤ -2) {v : ℝ} (hv : 0 < v) (x : ℝ) :
    ((x * v : ℝ) : ℂ) ^ Q * (Real.log |x * v| : ℂ) =
      (v : ℂ) ^ Q * (Real.log v : ℂ) * (x : ℂ) ^ Q +
        (v : ℂ) ^ Q * ((x : ℂ) ^ Q * (Real.log |x| : ℂ)) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [zero_zpow Q (by omega : Q ≠ 0)]
  · rw [abs_mul, abs_of_pos hv, Real.log_mul (abs_ne_zero.mpr hx) hv.ne', Complex.ofReal_mul,
      mul_zpow, Complex.ofReal_add]; ring

private lemma diophantineSum_zpow_log_pointwise {n : ℤ} (hn : n ≠ 0) {d : ℕ} (hd : 0 < d)
    {Q : ℤ} (hQ : Q ≤ -2) (c : ℕ+) :
    diophantineSum n (c : ℕ) d (fun k ↦ (k : ℂ) ^ Q * (Real.log |(k : ℝ)| : ℂ)) =
      (-1 : ℂ) ^ (Q + 1) * dvdDelta (c : ℕ) n * (n : ℂ) ^ Q * (Real.log |(n : ℝ)| : ℂ) +
        if (Nat.gcd (c : ℕ) d : ℤ) ∣ n then
          (scaleV (c : ℕ) d : ℂ) ^ Q * (Real.log (scaleV (c : ℕ) d) : ℂ) *
              (∑' m : ℤ, (((m : ℝ) + shiftU n (c : ℕ) d : ℝ) : ℂ) ^ Q) +
            (scaleV (c : ℕ) d : ℂ) ^ Q *
              (∑' m : ℤ, (((m : ℝ) + shiftU n (c : ℕ) d : ℝ) : ℂ) ^ Q *
                (Real.log |(m : ℝ) + shiftU n (c : ℕ) d| : ℂ))
        else 0 := by
  have hs1 : Summable (fun m : ℤ ↦ (((m : ℝ) + shiftU n (c : ℕ) d : ℝ) : ℂ) ^ Q) := by
    have h := HurwitzZeta.summable_int_add_zpow_neg (s := -Q) (by omega)
      ((shiftU n (c : ℕ) d : ℝ) : ℂ)
    rw [neg_neg] at h; exact h.congr fun _ ↦ by push_cast; rfl
  have hs2 : Summable (fun m : ℤ ↦ (((m : ℝ) + shiftU n (c : ℕ) d : ℝ) : ℂ) ^ Q *
      (Real.log |(m : ℝ) + shiftU n (c : ℕ) d| : ℂ)) := by
    have h := HurwitzZeta.summable_int_add_zpow_neg_mul_log (s := -Q) (by omega)
      (shiftU n (c : ℕ) d)
    rwa [neg_neg] at h
  let g : ℝ → ℂ := fun x ↦ (x : ℂ) ^ Q * (Real.log |x| : ℂ)
  have hsplit : ∀ m : ℤ, g (((m : ℝ) + shiftU n (c : ℕ) d) * scaleV (c : ℕ) d) =
      (scaleV (c : ℕ) d : ℂ) ^ Q * (Real.log (scaleV (c : ℕ) d) : ℂ) *
          (((m : ℝ) + shiftU n (c : ℕ) d : ℝ) : ℂ) ^ Q +
        (scaleV (c : ℕ) d : ℂ) ^ Q * ((((m : ℝ) + shiftU n (c : ℕ) d : ℝ) : ℂ) ^ Q *
          (Real.log |(m : ℝ) + shiftU n (c : ℕ) d| : ℂ)) :=
    fun _ ↦ zpow_mul_log_scale_split hQ (scaleV_pos c.ne_zero hd.ne') _
  rw [show (fun k : ℤ ↦ (k : ℂ) ^ Q * (Real.log |(k : ℝ)| : ℂ)) = fun k : ℤ ↦ g (k : ℝ) from
      funext fun _ ↦ by simp [g], diophantineSum_comp_cast_eq_ite (g := g) hn c.pos hd fun _ ↦ by
      simp_rw [hsplit]; exact (hs1.mul_left _).add (hs2.mul_left _)]
  by_cases hgcd : (Nat.gcd (c : ℕ) d : ℤ) ∣ n
  · rw [ite_eq_left hgcd, ite_eq_left hgcd]
    have hgn : -dvdDelta (c : ℕ) n * g (-(n : ℝ)) =
        (-1 : ℂ) ^ (Q + 1) * dvdDelta (c : ℕ) n * (n : ℂ) ^ Q * (Real.log |(n : ℝ)| : ℂ) := by
      dsimp only [g]
      rw [abs_neg, Complex.ofReal_neg, Complex.ofReal_intCast, show -(n : ℂ) = (-1 : ℂ) * (n : ℂ)
        by ring, mul_zpow, zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_one]; ring
    simp_rw [hsplit]
    rw [(hs1.mul_left _).tsum_add (hs2.mul_left _), tsum_mul_left, tsum_mul_left,
      show g 0 = 0 by simp [g, zero_zpow Q (by omega : Q ≠ 0)], mul_zero, sub_zero]
    linear_combination hgn
  · rw [ite_eq_right hgcd, ite_eq_right hgcd, add_zero, dvdDelta_of_not_dvd fun hcn ↦
      hgcd (dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left (c : ℕ) d)) hcn)]; ring

private lemma diophantineSum_zpow_log_neg (n : ℤ) (c d : ℕ) (Q : ℤ) :
    diophantineSum n c d (fun k ↦ ((-k : ℤ) : ℂ) ^ Q * (Real.log |((-k : ℤ) : ℝ)| : ℂ)) =
      (-1 : ℂ) ^ Q * diophantineSum n c d (fun k ↦ (k : ℂ) ^ Q * (Real.log |(k : ℝ)| : ℂ)) := by
  rw [diophantineSum_def, diophantineSum_def, ← tsum_mul_left]
  refine tsum_congr fun p ↦ ?_
  rw [Int.cast_neg, Int.cast_neg, abs_neg,
    show -((p.b * (c : ℤ) : ℤ) : ℂ) = (-1 : ℂ) * ((p.b * (c : ℤ) : ℤ) : ℂ) by ring, mul_zpow]
  ring

/-! ### 1. Lemma 3.2: Logarithmic Diophantine Sum Evaluation -/

/-- Difference of partial derivatives
$\bigl(\frac{\partial}{\partial t_1} - \frac{\partial}{\partial t_2}\bigr)
\bigl(\sum_{c \ge 1} c^{t_1} \gcd(c, d)^{t_2}\bigr)$ of `LSeries.gcdDirichletSeries`. -/
noncomputable def gcdDirichletLogDiff (d : ℕ) (t₁ t₂ : ℂ) : ℂ :=
  deriv (fun w ↦ LSeries.gcdDirichletSeries d w t₂) t₁ -
    deriv (fun w ↦ LSeries.gcdDirichletSeries d t₁ w) t₂

/-- Definitional unfolding of `gcdDirichletLogDiff`. -/
theorem gcdDirichletLogDiff_def (d : ℕ) (t₁ t₂ : ℂ) :
    gcdDirichletLogDiff d t₁ t₂ =
      deriv (fun w ↦ LSeries.gcdDirichletSeries d w t₂) t₁ -
        deriv (fun w ↦ LSeries.gcdDirichletSeries d t₁ w) t₂ := by rfl

private lemma scaleV_eq_mul_div_gcd {d : ℕ} (hd : 0 < d) (c : ℕ+) :
    scaleV (c : ℕ) d = ((c : ℕ) : ℝ) * ((d / Nat.gcd (c : ℕ) d : ℕ) : ℝ) := by
  rw [scaleV_def]
  have hg_pos : (0 : ℝ) < Nat.gcd (c : ℕ) d := Nat.cast_pos.mpr (Nat.gcd_pos_of_pos_right _ hd)
  have hd_fac : (d : ℝ) = ((d / Nat.gcd (c : ℕ) d : ℕ) : ℝ) * (Nat.gcd (c : ℕ) d : ℝ) := by
    exact_mod_cast (Nat.div_mul_cancel (Nat.gcd_dvd_right (c : ℕ) d)).symm
  rw [hd_fac, ← mul_assoc, mul_div_cancel_right₀ _ hg_pos.ne']

private lemma cpow_mul_scaleV_zpow (r₂ : ℂ) (Q : ℤ) (d : ℕ) (c : ℕ+) :
    ((c : ℕ) : ℂ) ^ r₂ * (scaleV (c : ℕ) d : ℂ) ^ Q =
      ((c : ℕ) : ℂ) ^ (r₂ + (Q : ℂ)) * ((d : ℂ) ^ Q / ((Nat.gcd (c : ℕ) d : ℕ) : ℂ) ^ Q) := by
  rw [scaleV_def, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_natCast,
    Complex.ofReal_natCast, Complex.ofReal_natCast, div_zpow, mul_zpow,
    cpow_add _ _ (Nat.cast_ne_zero.mpr c.ne_zero), cpow_intCast]; ring

private lemma log_scaleV_ofReal {d : ℕ} (hd : 0 < d) (c : ℕ+) :
    (Real.log (scaleV (c : ℕ) d) : ℂ) =
      (Real.log (c : ℕ) : ℂ) + (Real.log (d : ℝ) : ℂ) - (Real.log (Nat.gcd (c : ℕ) d) : ℂ) := by
  have hc : ((c : ℕ) : ℝ) ≠ 0 := (Nat.cast_pos.mpr c.pos).ne'
  have hd' : (d : ℝ) ≠ 0 := (Nat.cast_pos.mpr hd).ne'
  have hg : (Nat.gcd (c : ℕ) d : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.gcd_pos_of_pos_right _ hd)).ne'
  rw [scaleV_def, Real.log_div (mul_ne_zero hc hd') hg, Real.log_mul hc hd', Complex.ofReal_sub,
    Complex.ofReal_add]

private lemma norm_scaleV_term_le {n : ℤ} {d : ℕ} (hd : 0 < d) (hndvd : ¬ (d : ℤ) ∣ n)
    {r₂ : ℂ} {Q : ℤ} (hQ : Q ≤ -2) (c : ℕ+) :
    ‖if (Nat.gcd (c : ℕ) d : ℤ) ∣ n then
        ((c : ℕ) : ℂ) ^ r₂ * (scaleV (c : ℕ) d : ℂ) ^ Q * (Real.log (scaleV (c : ℕ) d) : ℂ) *
          ∑' m : ℤ, (((m : ℝ) + shiftU n (c : ℕ) d : ℝ) : ℂ) ^ Q
      else 0‖ ≤
      (1 + (2 : ℝ) ^ (1 - Q) * (∑' k : ℕ+, ((k : ℕ) : ℝ) ^ Q)) *
        (((c : ℕ) : ℝ) ^ (r₂.re + (Q : ℝ)) * Real.log (c : ℕ) +
          Real.log (d : ℕ) * ((c : ℕ) : ℝ) ^ (r₂.re + (Q : ℝ))) := by
  set M : ℝ := 1 + (2 : ℝ) ^ (1 - Q) * (∑' k : ℕ+, ((k : ℕ) : ℝ) ^ Q)
  have hM0 : 0 ≤ M := by
    have : 0 ≤ ∑' k : ℕ+, ((k : ℕ) : ℝ) ^ Q := tsum_nonneg fun _ ↦ zpow_nonneg (Nat.cast_nonneg _) _
    positivity
  by_cases hgcd : (Nat.gcd (c : ℕ) d : ℤ) ∣ n
  · rw [ite_eq_left hgcd]
    have hc_pos : (0 : ℝ) < (c : ℕ) := Nat.cast_pos.mpr c.pos
    have hd_pos : (0 : ℝ) < (d : ℕ) := Nat.cast_pos.mpr hd
    have hv_eq := scaleV_eq_mul_div_gcd hd c
    have hv_ge1 : (1 : ℝ) ≤ scaleV (c : ℕ) d := by
      rw [hv_eq]
      exact one_le_mul_of_one_le_of_one_le (by exact_mod_cast c.pos)
        (by exact_mod_cast (Nat.div_pos (Nat.le_of_dvd hd (Nat.gcd_dvd_right _ _))
          (Nat.gcd_pos_of_pos_right _ hd)))
    have hlog_le : Real.log (scaleV (c : ℕ) d) ≤ Real.log (c : ℕ) + Real.log (d : ℕ) :=
      (Real.log_le_log (by linarith) <| by
        rw [hv_eq]
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.div_le_self d _) hc_pos.le).trans_eq
        (Real.log_mul hc_pos.ne' hd_pos.ne')
    have hrew : ((c : ℕ) : ℂ) ^ r₂ * (scaleV (c : ℕ) d : ℂ) ^ Q *
          (Real.log (scaleV (c : ℕ) d) : ℂ) *
          (∑' m : ℤ, (((m : ℝ) + shiftU n (c : ℕ) d : ℝ) : ℂ) ^ Q) =
        ((c : ℕ) : ℂ) ^ (r₂ + (Q : ℂ)) * (Real.log (scaleV (c : ℕ) d) : ℂ) *
          (((d / Nat.gcd (c : ℕ) d : ℕ) : ℂ) ^ Q *
            ∑' m : ℤ, (((m : ℝ) + shiftU n (c : ℕ) d : ℝ) : ℂ) ^ Q) := by
      rw [hv_eq, Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_natCast, mul_zpow,
        cpow_add _ _ (Nat.cast_ne_zero.mpr c.ne_zero), cpow_intCast]; ring
    rw [hrew, norm_mul, norm_mul, Complex.norm_natCast_cpow_of_pos c.pos, Complex.add_re,
      Complex.intCast_re, Complex.norm_real, Real.norm_of_nonneg (Real.log_nonneg hv_ge1)]
    have hbd := norm_div_gcd_zpow_mul_tsum_le hd.ne' hgcd hndvd hQ
    calc ((c : ℕ) : ℝ) ^ (r₂.re + (Q : ℝ)) * Real.log (scaleV (c : ℕ) d) *
          ‖((d / Nat.gcd (c : ℕ) d : ℕ) : ℂ) ^ Q *
            ∑' m : ℤ, (((m : ℝ) + shiftU n (c : ℕ) d : ℝ) : ℂ) ^ Q‖
        ≤ ((c : ℕ) : ℝ) ^ (r₂.re + (Q : ℝ)) * (Real.log (c : ℕ) + Real.log (d : ℕ)) * M := by gcongr
      _ = M * (((c : ℕ) : ℝ) ^ (r₂.re + (Q : ℝ)) * Real.log (c : ℕ) +
            Real.log (d : ℕ) * ((c : ℕ) : ℝ) ^ (r₂.re + (Q : ℝ))) := by ring
  · rw [ite_eq_right hgcd, norm_zero]
    have : 0 ≤ Real.log (c : ℕ) := Real.log_nonneg (by exact_mod_cast c.pos)
    have : 0 ≤ Real.log (d : ℕ) := Real.log_nonneg (by exact_mod_cast hd)
    have : 0 ≤ ((c : ℕ) : ℝ) ^ (r₂.re + (Q : ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg _) _
    positivity

/-- Absolute summability of the middle `c : ℕ+` series in the `d ∤ n` branch of Lemma 3.2. -/
theorem summable_pnat_cpow_mul_scaleV_zpow_log_mul_tsum {n : ℤ} {r₂ : ℂ} {d : ℕ} (hd : 0 < d)
    (hndvd : ¬ (d : ℤ) ∣ n) {Q : ℤ} (hQ : Q ≤ -2) (hr₂ : r₂.re + (Q : ℝ) < -1) :
    Summable (fun c : ℕ+ ↦ if (Nat.gcd (c : ℕ) d : ℤ) ∣ n then
      ((c : ℕ) : ℂ) ^ r₂ * (scaleV (c : ℕ) d : ℂ) ^ Q * (Real.log (scaleV (c : ℕ) d) : ℂ) *
        ∑' m : ℤ, (((m : ℝ) + shiftU n (c : ℕ) d : ℝ) : ℂ) ^ Q
      else 0) :=
  Summable.of_norm_bounded (((summable_pnat_rpow_mul_log_of_lt_neg_one hr₂).add
    ((summable_pnat_rpow_of_lt_neg_one hr₂).mul_left (Real.log (d : ℕ)))).mul_left _)
    (norm_scaleV_term_le hd hndvd hQ)

private lemma summable_pnat_hurwitz_log_branch {n : ℤ} {r₂ : ℂ} {d : ℕ} (hd : 0 < d)
    {Q : ℤ} (hr₂ : r₂.re + (Q : ℝ) < -1) :
    Summable (fun c : ℕ+ ↦
      ((c : ℕ) : ℂ) ^ (r₂ + (Q : ℂ)) * ((d : ℂ) ^ Q / ((Nat.gcd (c : ℕ) d : ℕ) : ℂ) ^ Q) *
        ∑' m : ℤ, (((m : ℝ) + shiftU n (c : ℕ) d : ℝ) : ℂ) ^ Q *
          (Real.log |(m : ℝ) + shiftU n (c : ℕ) d| : ℂ)) := by
  let ψ : ℕ → ℂ := fun c ↦ ((d : ℂ) ^ Q / ((Nat.gcd c d : ℕ) : ℂ) ^ Q) *
    ∑' m : ℤ, (((m : ℝ) + shiftU n c d : ℝ) : ℂ) ^ Q * (Real.log |(m : ℝ) + shiftU n c d| : ℂ)
  refine Summable.of_norm_bounded ((summable_pnat_rpow_of_lt_neg_one hr₂).mul_left
    (∑ c' ∈ Finset.Icc 1 d, ‖ψ c'‖)) fun c ↦ ?_
  set c' : ℕ := ((c : ℕ) - 1) % d + 1
  set j : ℕ := ((c : ℕ) - 1) / d
  have hc_eq : (c : ℕ) = c' + j * d := by
    have := c.pos; have := Nat.mod_add_div ((c : ℕ) - 1) d
    rw [mul_comm j d]; dsimp only [c', j]; omega
  have hψ_eq : ψ (c : ℕ) = ψ c' := by
    dsimp only [ψ]; rw [hc_eq, Nat.gcd_add_mul_right_left, shiftU_add_mul_self]
  rw [mul_assoc]
  change ‖((c : ℕ) : ℂ) ^ (r₂ + (Q : ℂ)) * ψ (c : ℕ)‖ ≤ _
  rw [norm_mul, Complex.norm_natCast_cpow_of_pos c.pos, Complex.add_re, Complex.intCast_re, hψ_eq,
    mul_comm]
  exact mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun _ _ ↦ norm_nonneg _)
    (Finset.mem_Icc.mpr ⟨Nat.succ_pos _, Nat.succ_le_of_lt (Nat.mod_lt _ hd)⟩))
    (Real.rpow_nonneg (Nat.cast_nonneg _) _)

private lemma pnat_cpow_mul_diophantineSum_zpow_log_dvd_pt {n : ℤ} (hn : n ≠ 0) (r₂ : ℂ)
    {d : ℕ} (hd : 0 < d) (hdn : (d : ℤ) ∣ n) {Q : ℤ} (hQ : Q ≤ -2) (c : ℕ+) :
    ((c : ℕ) : ℂ) ^ r₂ *
      diophantineSum n (c : ℕ) d (fun k ↦ (k : ℂ) ^ Q * (Real.log |(k : ℝ)| : ℂ)) =
      ((-1 : ℂ) ^ (Q + 1) * (n : ℂ) ^ Q * (Real.log |(n : ℝ)| : ℂ)) *
        (((c : ℕ) : ℂ) ^ r₂ * dvdDelta (c : ℕ) n) +
      ((2 * evenDelta Q * (d : ℂ) ^ Q * riemannZeta (-(Q : ℂ))) *
        (((c : ℕ) : ℂ) ^ (r₂ + (Q : ℂ)) * ((Nat.gcd (c : ℕ) d : ℕ) : ℂ) ^ (-(Q : ℂ)) *
          (Real.log (c : ℕ) : ℂ)) +
      (-(2 * evenDelta Q * (d : ℂ) ^ Q * riemannZeta (-(Q : ℂ)))) *
        (((c : ℕ) : ℂ) ^ (r₂ + (Q : ℂ)) * ((Nat.gcd (c : ℕ) d : ℕ) : ℂ) ^ (-(Q : ℂ)) *
          (Real.log (Nat.gcd (c : ℕ) d) : ℂ))) +
      (2 * evenDelta Q * (d : ℂ) ^ Q *
        ((Real.log (d : ℝ) : ℂ) * riemannZeta (-(Q : ℂ)) - deriv riemannZeta (-(Q : ℂ)))) *
        (((c : ℕ) : ℂ) ^ (r₂ + (Q : ℂ)) * ((Nat.gcd (c : ℕ) d : ℕ) : ℂ) ^ (-(Q : ℂ))) := by
  have hgcd : (Nat.gcd (c : ℕ) d : ℤ) ∣ n :=
    dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right (c : ℕ) d)) hdn
  rw [diophantineSum_zpow_log_pointwise hn hd hQ c, ite_eq_left hgcd, shiftU_eq_zero_of_dvd hdn]
  simp_rw [add_zero]
  rw [tsum_int_zpow_eq_two_mul_evenDelta_mul_zeta hQ,
    tsum_int_zpow_mul_log_eq_neg_two_mul_evenDelta_mul_deriv_zeta hQ]
  have hv_pow : ((c : ℕ) : ℂ) ^ r₂ * (scaleV (c : ℕ) d : ℂ) ^ Q =
      ((c : ℕ) : ℂ) ^ (r₂ + (Q : ℂ)) * (d : ℂ) ^ Q *
        ((Nat.gcd (c : ℕ) d : ℕ) : ℂ) ^ (-(Q : ℂ)) := by
    rw [cpow_mul_scaleV_zpow, div_eq_mul_inv, cpow_neg, cpow_intCast]; ring
  linear_combination
    (2 * evenDelta Q * riemannZeta (-(Q : ℂ)) * (Real.log (scaleV (c : ℕ) d) : ℂ) -
      2 * evenDelta Q * deriv riemannZeta (-(Q : ℂ))) * hv_pow +
    (2 * evenDelta Q * (d : ℂ) ^ Q * riemannZeta (-(Q : ℂ)) *
      (((c : ℕ) : ℂ) ^ (r₂ + (Q : ℂ)) * ((Nat.gcd (c : ℕ) d : ℕ) : ℂ) ^ (-(Q : ℂ)))) *
      log_scaleV_ofReal hd c

private lemma pnat_cpow_mul_diophantineSum_zpow_log_not_dvd_pt {n : ℤ} (hn : n ≠ 0) (r₂ : ℂ)
    {d : ℕ} (hd : 0 < d) {Q : ℤ} (hQ : Q ≤ -2) (c : ℕ+) :
    ((c : ℕ) : ℂ) ^ r₂ *
      diophantineSum n (c : ℕ) d (fun k ↦ (k : ℂ) ^ Q * (Real.log |(k : ℝ)| : ℂ)) =
      ((-1 : ℂ) ^ (Q + 1) * (n : ℂ) ^ Q * (Real.log |(n : ℝ)| : ℂ)) *
        (((c : ℕ) : ℂ) ^ r₂ * dvdDelta (c : ℕ) n) +
      (if (Nat.gcd (c : ℕ) d : ℤ) ∣ n then
        ((c : ℕ) : ℂ) ^ r₂ * (scaleV (c : ℕ) d : ℂ) ^ Q * (Real.log (scaleV (c : ℕ) d) : ℂ) *
          ∑' m : ℤ, (((m : ℝ) + shiftU n (c : ℕ) d : ℝ) : ℂ) ^ Q
        else 0) +
      (if (Nat.gcd (c : ℕ) d : ℤ) ∣ n then
        ((c : ℕ) : ℂ) ^ (r₂ + (Q : ℂ)) * ((d : ℂ) ^ Q / ((Nat.gcd (c : ℕ) d : ℕ) : ℂ) ^ Q) *
          ∑' m : ℤ, (((m : ℝ) + shiftU n (c : ℕ) d : ℝ) : ℂ) ^ Q *
            (Real.log |(m : ℝ) + shiftU n (c : ℕ) d| : ℂ)
        else 0) := by
  rw [diophantineSum_zpow_log_pointwise hn hd hQ c]
  by_cases hgcd : (Nat.gcd (c : ℕ) d : ℤ) ∣ n
  · rw [ite_eq_left hgcd, ite_eq_left hgcd, ite_eq_left hgcd]
    linear_combination (∑' m : ℤ, (((m : ℝ) + shiftU n (c : ℕ) d : ℝ) : ℂ) ^ Q *
      (Real.log |(m : ℝ) + shiftU n (c : ℕ) d| : ℂ)) * cpow_mul_scaleV_zpow r₂ Q d c
  · rw [ite_eq_right hgcd, ite_eq_right hgcd, ite_eq_right hgcd]; ring

/-- Absolute summability of the logarithmic Diophantine series over `c : ℕ+` in Lemma 3.2. -/
theorem summable_pnat_cpow_mul_diophantineSum_zpow_log {n : ℤ} (hn : n ≠ 0) {r₂ : ℂ} {d : ℕ}
    (hd : 0 < d) {Q : ℤ} (hQ : Q ≤ -2) (hr₂ : r₂.re + (Q : ℝ) < -1) :
    Summable (fun c : ℕ+ ↦ ((c : ℕ) : ℂ) ^ r₂ *
      diophantineSum n (c : ℕ) d (fun k ↦ (k : ℂ) ^ Q * (Real.log |(k : ℝ)| : ℂ))) := by
  have hA := (summable_pnat_cpow_mul_dvdDelta hn r₂).mul_left
    ((-1 : ℂ) ^ (Q + 1) * (n : ℂ) ^ Q * (Real.log |(n : ℝ)| : ℂ))
  by_cases hdn : (d : ℤ) ∣ n
  · have ht₁ : (r₂ + (Q : ℂ)).re < -1 := by simpa using hr₂
    have hB₁ := (LSeries.summable_cpow_mul_gcd_cpow_mul_log_left hd.ne' ht₁ (-(Q : ℂ))).mul_left
      (2 * evenDelta Q * (d : ℂ) ^ Q * riemannZeta (-(Q : ℂ)))
    have hB₂ := (LSeries.summable_cpow_mul_gcd_cpow_mul_log_right hd.ne' ht₁ (-(Q : ℂ))).mul_left
      (-(2 * evenDelta Q * (d : ℂ) ^ Q * riemannZeta (-(Q : ℂ))))
    have hC := (LSeries.summable_cpow_mul_gcd_cpow hd.ne' ht₁ (-(Q : ℂ))).mul_left
      (2 * evenDelta Q * (d : ℂ) ^ Q *
        ((Real.log (d : ℝ) : ℂ) * riemannZeta (-(Q : ℂ)) - deriv riemannZeta (-(Q : ℂ))))
    exact ((hA.add (hB₁.add hB₂)).add hC).congr fun c ↦
      (pnat_cpow_mul_diophantineSum_zpow_log_dvd_pt hn r₂ hd hdn hQ c).symm
  · have hB := summable_pnat_cpow_mul_scaleV_zpow_log_mul_tsum hd hdn hQ hr₂
    have hC := summable_ite_of_summable (p := fun c : ℕ+ ↦ (Nat.gcd (c : ℕ) d : ℤ) ∣ n)
      (summable_pnat_hurwitz_log_branch (n := n) hd hr₂)
    exact ((hA.add hB).add hC).congr fun c ↦
      (pnat_cpow_mul_diophantineSum_zpow_log_not_dvd_pt hn r₂ hd hQ c).symm

/-- **Lemma 3.2, $d \mid n$ branch** (`\eqref{eq:sums_with_log_d_divides_n_part}`, with the
corrected $\partial_{t_1} - \partial_{t_2}$ sign). -/
theorem tsum_pnat_cpow_mul_diophantineSum_zpow_log_of_dvd {n : ℤ} (hn : n ≠ 0) {r₂ : ℂ} {d : ℕ}
    (hd : 0 < d) (hdn : (d : ℤ) ∣ n) {Q : ℤ} (hQ : Q ≤ -2) (hr₂ : r₂.re + (Q : ℝ) < -1) :
    (∑' c : ℕ+, ((c : ℕ) : ℂ) ^ r₂ *
        diophantineSum n (c : ℕ) d (fun k ↦ (k : ℂ) ^ Q * (Real.log |(k : ℝ)| : ℂ))) =
      (-1 : ℂ) ^ (Q + 1) * intSigma r₂ n * (n : ℂ) ^ Q * (Real.log |(n : ℝ)| : ℂ) +
      2 * evenDelta Q * (d : ℂ) ^ Q * riemannZeta (-(Q : ℂ)) *
        gcdDirichletLogDiff d (r₂ + (Q : ℂ)) (-(Q : ℂ)) +
      2 * evenDelta Q * (d : ℂ) ^ Q *
        ((Real.log (d : ℝ) : ℂ) * riemannZeta (-(Q : ℂ)) - deriv riemannZeta (-(Q : ℂ))) *
        LSeries.gcdDirichletSeries d (r₂ + (Q : ℂ)) (-(Q : ℂ)) := by
  have ht₁ : (r₂ + (Q : ℂ)).re < -1 := by simpa using hr₂
  have hA := (summable_pnat_cpow_mul_dvdDelta hn r₂).mul_left
    ((-1 : ℂ) ^ (Q + 1) * (n : ℂ) ^ Q * (Real.log |(n : ℝ)| : ℂ))
  have hB₁ := (LSeries.summable_cpow_mul_gcd_cpow_mul_log_left hd.ne' ht₁ (-(Q : ℂ))).mul_left
    (2 * evenDelta Q * (d : ℂ) ^ Q * riemannZeta (-(Q : ℂ)))
  have hB₂ := (LSeries.summable_cpow_mul_gcd_cpow_mul_log_right hd.ne' ht₁ (-(Q : ℂ))).mul_left
    (-(2 * evenDelta Q * (d : ℂ) ^ Q * riemannZeta (-(Q : ℂ))))
  have hC := (LSeries.summable_cpow_mul_gcd_cpow hd.ne' ht₁ (-(Q : ℂ))).mul_left
    (2 * evenDelta Q * (d : ℂ) ^ Q *
      ((Real.log (d : ℝ) : ℂ) * riemannZeta (-(Q : ℂ)) - deriv riemannZeta (-(Q : ℂ))))
  rw [tsum_congr (pnat_cpow_mul_diophantineSum_zpow_log_dvd_pt hn r₂ hd hdn hQ),
    (hA.add (hB₁.add hB₂)).tsum_add hC, hA.tsum_add (hB₁.add hB₂), hB₁.tsum_add hB₂,
    tsum_mul_left, tsum_mul_left, tsum_mul_left, tsum_mul_left,
    tsum_pnat_cpow_mul_dvdDelta_eq_intSigma hn r₂,
    ← LSeries.deriv_gcdDirichletSeries_left_eq_tsum hd.ne' ht₁ (-(Q : ℂ)),
    ← LSeries.deriv_gcdDirichletSeries_right_eq_tsum hd.ne' ht₁ (-(Q : ℂ)),
    LSeries.tsum_cpow_mul_gcd_cpow hd.ne' ht₁ (-(Q : ℂ)), gcdDirichletLogDiff_def]; ring

/-- **Lemma 3.2, $d \nmid n$ branch** (with the explicit `c : ℕ+` sum and inner `gcd(c', d)^Q`
divisor). -/
theorem tsum_pnat_cpow_mul_diophantineSum_zpow_log_of_not_dvd {n : ℤ} (hn : n ≠ 0) {r₂ : ℂ}
    {d : ℕ} (hd : 0 < d) (hndvd : ¬ (d : ℤ) ∣ n) {Q : ℤ} (hQ : Q ≤ -2)
    (hr₂ : r₂.re + (Q : ℝ) < -1) :
    (∑' c : ℕ+, ((c : ℕ) : ℂ) ^ r₂ *
        diophantineSum n (c : ℕ) d (fun k ↦ (k : ℂ) ^ Q * (Real.log |(k : ℝ)| : ℂ))) =
      (-1 : ℂ) ^ (Q + 1) * intSigma r₂ n * (n : ℂ) ^ Q * (Real.log |(n : ℝ)| : ℂ) +
      (∑' c : ℕ+, if (Nat.gcd (c : ℕ) d : ℤ) ∣ n then
        ((c : ℕ) : ℂ) ^ r₂ * (scaleV (c : ℕ) d : ℂ) ^ Q * (Real.log (scaleV (c : ℕ) d) : ℂ) *
          ∑' m : ℤ, (((m : ℝ) + shiftU n (c : ℕ) d : ℝ) : ℂ) ^ Q
        else 0) +
      (d : ℂ) ^ (r₂ + 2 * (Q : ℂ)) *
        ∑ c' ∈ (Finset.Icc 1 d).filter (fun c' ↦ (Nat.gcd c' d : ℤ) ∣ n),
          (HurwitzZeta.complexHurwitzZeta (-r₂ - (Q : ℂ)) (((c' : ℕ) : ℂ) / (d : ℂ)) /
            ((Nat.gcd c' d : ℕ) : ℂ) ^ Q) *
            ∑' m : ℤ, (((m : ℝ) + shiftU n c' d : ℝ) : ℂ) ^ Q *
              (Real.log |(m : ℝ) + shiftU n c' d| : ℂ) := by
  let fC : ℕ → ℂ := fun c ↦ ((c : ℕ) : ℂ) ^ (r₂ + (Q : ℂ)) *
    ((d : ℂ) ^ Q / ((Nat.gcd c d : ℕ) : ℂ) ^ Q) *
    ∑' m : ℤ, (((m : ℝ) + shiftU n c d : ℝ) : ℂ) ^ Q * (Real.log |(m : ℝ) + shiftU n c d| : ℂ)
  have hA := (summable_pnat_cpow_mul_dvdDelta hn r₂).mul_left
    ((-1 : ℂ) ^ (Q + 1) * (n : ℂ) ^ Q * (Real.log |(n : ℝ)| : ℂ))
  have hB := summable_pnat_cpow_mul_scaleV_zpow_log_mul_tsum hd hndvd hQ hr₂
  have hfC : Summable (fun c : ℕ+ ↦ fC (c : ℕ)) := summable_pnat_hurwitz_log_branch hd hr₂
  have hC := summable_ite_of_summable (p := fun c : ℕ+ ↦ (Nat.gcd (c : ℕ) d : ℤ) ∣ n) hfC
  rw [tsum_congr (pnat_cpow_mul_diophantineSum_zpow_log_not_dvd_pt hn r₂ hd hQ),
    (hA.add hB).tsum_add hC, hA.tsum_add hB, tsum_mul_left,
    tsum_pnat_cpow_mul_dvdDelta_eq_intSigma hn r₂]
  have hAeq : (-1 : ℂ) ^ (Q + 1) * (n : ℂ) ^ Q * (Real.log |(n : ℝ)| : ℂ) * intSigma r₂ n =
      (-1 : ℂ) ^ (Q + 1) * intSigma r₂ n * (n : ℂ) ^ Q * (Real.log |(n : ℝ)| : ℂ) := by ring
  rw [hAeq]; congr 1
  change (∑' c : ℕ+, if (Nat.gcd (c : ℕ) d : ℤ) ∣ n then fC (c : ℕ) else 0) = _
  rw [tsum_pnat_gcd_dvd_eq_sum_Icc_tsum hd hfC, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c' _ ↦ ?_
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hre : 1 < (-r₂ - (Q : ℂ)).re := by
    rw [Complex.sub_re, Complex.neg_re, Complex.intCast_re]; linarith
  have hinner : (∑' j : ℕ, ((c' + j * d : ℕ) : ℂ) ^ (r₂ + (Q : ℂ))) =
      (d : ℂ) ^ (r₂ + (Q : ℂ)) *
        HurwitzZeta.complexHurwitzZeta (-r₂ - (Q : ℂ)) (((c' : ℕ) : ℂ) / (d : ℂ)) := by
    rw [HurwitzZeta.complexHurwitzZeta_eq_tsum_of_one_lt_re hre, ← tsum_mul_left]
    refine tsum_congr fun j ↦ ?_
    have hfac : ((c' + j * d : ℕ) : ℝ) = (d : ℝ) * ((j : ℝ) + (c' : ℝ) / (d : ℝ)) := by
      push_cast; field_simp [hd_pos.ne']; ring
    have hcast : ((c' + j * d : ℕ) : ℂ) =
        (((d : ℝ) : ℂ) * (((j : ℝ) + (c' : ℝ) / (d : ℝ) : ℝ) : ℂ)) := by
      rw [← Complex.ofReal_mul, ← hfac, Complex.ofReal_natCast]
    rw [hcast, Complex.mul_cpow_ofReal_nonneg hd_pos.le (by positivity), Complex.ofReal_natCast,
      show -(-r₂ - (Q : ℂ)) = r₂ + (Q : ℂ) by ring]; push_cast; rfl
  have hcongr : (fun j : ℕ ↦ fC (c' + j * d)) = fun j : ℕ ↦
      ((c' + j * d : ℕ) : ℂ) ^ (r₂ + (Q : ℂ)) * (((d : ℂ) ^ Q / ((Nat.gcd c' d : ℕ) : ℂ) ^ Q) *
        ∑' m : ℤ, (((m : ℝ) + shiftU n c' d : ℝ) : ℂ) ^ Q *
          (Real.log |(m : ℝ) + shiftU n c' d| : ℂ)) := funext fun _ ↦ by
    simp only [fC, Nat.gcd_add_mul_right_left, shiftU_add_mul_self, mul_assoc]
  rw [hcongr, tsum_mul_right, hinner,
    show (d : ℂ) ^ (r₂ + 2 * (Q : ℂ)) = (d : ℂ) ^ (r₂ + (Q : ℂ)) * (d : ℂ) ^ Q by
      rw [show r₂ + 2 * (Q : ℂ) = (r₂ + (Q : ℂ)) + (Q : ℂ) by ring,
        cpow_add _ _ (Nat.cast_ne_zero.mpr hd.ne'), cpow_intCast]]; ring

/-- Closed-form evaluation of `deriv (fun w ↦ LSeries.gcdDirichletSeries 2 (-3) w) 2` as
`riemannZeta 3 * Real.log 2 / 2`. -/
theorem deriv_gcdDirichletSeries_right_two_neg_three_two :
    deriv (fun w ↦ LSeries.gcdDirichletSeries 2 (-3) w) 2 =
      riemannZeta 3 * (Real.log 2 : ℂ) / 2 := by
  have hfun : (fun w : ℂ ↦ LSeries.gcdDirichletSeries 2 (-3) w) =
      fun w ↦ riemannZeta 3 * (7 / 8 + (2 : ℂ) ^ w / 8) := by
    ext w
    rw [LSeries.gcdDirichletSeries_def, show -(-3 : ℂ) = 3 by norm_num]
    have h2ep := LSeries.gcdEulerProduct_prime_pow Nat.prime_two 1 (3 - w) w
    rw [pow_one] at h2ep
    rw [h2ep, LSeries.gcdEulerFactor_def]
    simp only [Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, neg_one_mul, Nat.cast_ofNat]
    have hpow : (2 : ℂ) ^ (-w) * (2 : ℂ) ^ (-(3 - w)) = (2 : ℂ) ^ (-3 : ℂ) := by
      rw [← cpow_add _ _ (by norm_num)]; congr 1; ring
    have hpow2 : (2 : ℂ) ^ (-(3 - w)) = (2 : ℂ) ^ w * (2 : ℂ) ^ (-3 : ℂ) := by
      rw [← cpow_add _ _ (by norm_num)]; congr 1; ring
    have h2m3 : (2 : ℂ) ^ (-3 : ℂ) = 1 / 8 := by
      rw [cpow_neg, show (2 : ℂ) ^ (3 : ℂ) = 8 by norm_num, one_div]
    have hsub : (1 - (2 : ℂ) ^ (-w)) * (2 : ℂ) ^ (-(3 - w)) =
        (2 : ℂ) ^ w * (2 : ℂ) ^ (-3 : ℂ) - (2 : ℂ) ^ (-3 : ℂ) := by
      linear_combination hpow2 - hpow
    rw [hsub, h2m3]; ring
  rw [hfun]
  have hpow : HasDerivAt (fun w : ℂ ↦ (2 : ℂ) ^ w) (4 * (Real.log 2 : ℂ)) 2 := by
    have h := (hasDerivAt_id (2 : ℂ)).const_cpow (Or.inl (by norm_num : (2 : ℂ) ≠ 0))
    refine h.congr_deriv ?_
    dsimp only [id]
    rw [show (2 : ℂ) ^ (2 : ℂ) = 4 by norm_num, Complex.ofReal_log (by norm_num : (0 : ℝ) ≤ 2),
      Complex.ofReal_ofNat]; ring
  have hd : HasDerivAt (fun w : ℂ ↦ riemannZeta 3 * (7 / 8 + (2 : ℂ) ^ w / 8))
      (riemannZeta 3 * (Real.log 2 : ℂ) / 2) 2 := by
    have h := ((hpow.div_const 8).const_add (7 / 8 : ℂ)).const_mul (riemannZeta 3)
    exact h.congr_deriv (by ring)
  exact hd.deriv

/-- Nonvanishing of `deriv (fun w ↦ LSeries.gcdDirichletSeries 2 (-3) w) 2`. -/
theorem deriv_gcdDirichletSeries_right_ne_zero :
    deriv (fun w ↦ LSeries.gcdDirichletSeries 2 (-3) w) 2 ≠ 0 := by
  rw [deriv_gcdDirichletSeries_right_two_neg_three_two]
  have hζ3 : riemannZeta 3 ≠ 0 := fun h ↦ by
    have hpos : 0 < (riemannZeta ((3 : ℝ) : ℂ)).re := riemannZeta_re_pos_of_one_lt (by norm_num)
    rw [show ((3 : ℝ) : ℂ) = 3 by norm_num, h, Complex.zero_re] at hpos
    exact lt_irrefl 0 hpos
  exact div_ne_zero (mul_ne_zero hζ3 (Complex.ofReal_ne_zero.mpr (Real.log_pos one_lt_two).ne'))
    (by norm_num)

/-- Differential-operator sign witness at `(d, t₁, t₂) = (2, -3, 2)`:
`(∂ / ∂t₁ - ∂ / ∂t₂) gcdDirichletSeries ≠ (∂ / ∂t₁ + ∂ / ∂t₂) gcdDirichletSeries`. -/
theorem deriv_gcdDirichletSeries_sub_ne_add :
    deriv (fun w ↦ LSeries.gcdDirichletSeries 2 w 2) (-3) -
        deriv (fun w ↦ LSeries.gcdDirichletSeries 2 (-3) w) 2 ≠
      deriv (fun w ↦ LSeries.gcdDirichletSeries 2 w 2) (-3) +
        deriv (fun w ↦ LSeries.gcdDirichletSeries 2 (-3) w) 2 := by
  intro h
  exact deriv_gcdDirichletSeries_right_ne_zero (by linear_combination -h / 2)

/-- Counterexample witness for the printed $+\partial/\partial t_2$ sign in Lemma 3.2 at
`(n, d, r₂, Q) = (2, 2, -1, -2)`. -/
theorem tsum_pnat_cpow_mul_diophantineSum_zpow_log_ne_printed_add_sign :
    (∑' c : ℕ+, ((c : ℕ) : ℂ) ^ (-1 : ℂ) *
        diophantineSum 2 (c : ℕ) 2 (fun k ↦ (k : ℂ) ^ (-2 : ℤ) * (Real.log |(k : ℝ)| : ℂ))) ≠
      (-1 : ℂ) ^ ((-2 : ℤ) + 1) * intSigma (-1) 2 * (2 : ℂ) ^ (-2 : ℤ) *
        (Real.log |(2 : ℝ)| : ℂ) +
      2 * evenDelta (-2) * (2 : ℂ) ^ (-2 : ℤ) * riemannZeta (-((-2 : ℤ) : ℂ)) *
        (deriv (fun w ↦ LSeries.gcdDirichletSeries 2 w (-((-2 : ℤ) : ℂ))) ((-1 : ℂ) + (-2 : ℤ)) +
          deriv (fun w ↦ LSeries.gcdDirichletSeries 2 ((-1 : ℂ) + (-2 : ℤ)) w)
            (-((-2 : ℤ) : ℂ))) +
      2 * evenDelta (-2) * (2 : ℂ) ^ (-2 : ℤ) *
        ((Real.log (2 : ℝ) : ℂ) * riemannZeta (-((-2 : ℤ) : ℂ)) -
          deriv riemannZeta (-((-2 : ℤ) : ℂ))) *
        LSeries.gcdDirichletSeries 2 ((-1 : ℂ) + (-2 : ℤ)) (-((-2 : ℤ) : ℂ)) := by
  rw [tsum_pnat_cpow_mul_diophantineSum_zpow_log_of_dvd (by decide) (by decide) (by decide)
    (by decide) (by norm_num)]
  intro heq
  have hnorm : ((-1 : ℂ) + ((-2 : ℤ) : ℂ)) = (-3 : ℂ) ∧ -((-2 : ℤ) : ℂ) = (2 : ℂ) := by norm_num
  rw [gcdDirichletLogDiff_def, hnorm.1, hnorm.2, evenDelta_of_dvd (by decide)] at heq
  have hmul : (2 : ℂ) * 1 * (2 : ℂ) ^ (-2 : ℤ) * riemannZeta 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) one_ne_zero)
      (zpow_ne_zero _ (by norm_num))) riemannZeta_two_ne_zero
  have hdiff : (2 : ℂ) * 1 * (2 : ℂ) ^ (-2 : ℤ) * riemannZeta 2 *
      ((deriv (fun w ↦ LSeries.gcdDirichletSeries 2 w 2) (-3) -
          deriv (fun w ↦ LSeries.gcdDirichletSeries 2 (-3) w) 2) -
        (deriv (fun w ↦ LSeries.gcdDirichletSeries 2 w 2) (-3) +
          deriv (fun w ↦ LSeries.gcdDirichletSeries 2 (-3) w) 2)) = 0 := by linear_combination heq
  exact deriv_gcdDirichletSeries_sub_ne_add
    (sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hmul))

/-! ### 2. Theorem 1.2: Exact Shifted Convolution Evaluation -/

private lemma summable_log_unfold_pair {r₂ : ℂ} {Q : ℤ} (hQ : Q ≤ -2)
    (hr₂ : r₂.re + (Q : ℝ) < -1) :
    Summable (fun x : ℕ+ × ℕ+ ↦ ((x.1 : ℕ) : ℝ) ^ r₂.re *
      ‖((((x.2 : ℕ) : ℤ) * ((x.1 : ℕ) : ℤ) : ℤ) : ℂ) ^ Q *
        (Real.log |((((x.2 : ℕ) : ℤ) * ((x.1 : ℕ) : ℤ) : ℤ) : ℝ)| : ℂ)‖) := by
  have hQlt : (Q : ℝ) < -1 := by exact_mod_cast (by omega : Q < -1)
  have hp1 := summable_prod_mul_pnat (fun _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _)
    (fun b ↦ mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      (Real.log_nonneg (by exact_mod_cast b.pos)))
    (summable_pnat_rpow_of_lt_neg_one hr₂) (summable_pnat_rpow_mul_log_of_lt_neg_one hQlt)
  have hp2 := summable_prod_mul_pnat
    (fun c ↦ mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      (Real.log_nonneg (by exact_mod_cast c.pos)))
    (fun _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _)
    (summable_pnat_rpow_mul_log_of_lt_neg_one hr₂) (summable_pnat_rpow_of_lt_neg_one hQlt)
  refine (hp1.add hp2).congr fun x ↦ ?_
  have hc_pos : (0 : ℝ) < (x.1 : ℕ) := Nat.cast_pos.mpr x.1.pos
  have hb_pos : (0 : ℝ) < (x.2 : ℕ) := Nat.cast_pos.mpr x.2.pos
  have hnorm1 : ‖((((x.2 : ℕ) : ℤ) * ((x.1 : ℕ) : ℤ) : ℤ) : ℂ) ^ Q‖ =
      ((x.2 : ℕ) : ℝ) ^ (Q : ℝ) * ((x.1 : ℕ) : ℝ) ^ (Q : ℝ) := by
    rw [norm_zpow, Int.cast_mul, Int.cast_natCast, Int.cast_natCast, norm_mul,
      Complex.norm_natCast, Complex.norm_natCast, mul_zpow, Real.rpow_intCast, Real.rpow_intCast]
  have hnorm2 : ‖(Real.log |((((x.2 : ℕ) : ℤ) * ((x.1 : ℕ) : ℤ) : ℤ) : ℝ)| : ℂ)‖ =
      Real.log (x.2 : ℕ) + Real.log (x.1 : ℕ) := by
    rw [Int.cast_mul, Int.cast_natCast, Int.cast_natCast, abs_of_pos (mul_pos hb_pos hc_pos),
      Complex.norm_real, Real.norm_of_nonneg (Real.log_nonneg
        (one_le_mul_of_one_le_of_one_le (by exact_mod_cast x.2.pos) (by exact_mod_cast x.1.pos))),
      Real.log_mul hb_pos.ne' hc_pos.ne']
  rw [norm_mul, hnorm1, hnorm2, Real.rpow_add hc_pos]; ring

private lemma norm_zpow_log_even (Q : ℤ) (k : ℤ) :
    ‖((-k : ℤ) : ℂ) ^ Q * (Real.log |((-k : ℤ) : ℝ)| : ℂ)‖ =
      ‖(k : ℂ) ^ Q * (Real.log |(k : ℝ)| : ℂ)‖ := by
  rw [Int.cast_neg, Int.cast_neg, abs_neg, norm_mul, norm_mul, norm_zpow, norm_zpow, norm_neg]

/-- Unconditional absolute summability of the logarithmic shifted divisor convolution sum in
Theorem 1.2 for `r₁.re < -1`, integer `Q ≤ -2`, and `r₂.re + Q < -1`. -/
theorem summable_shiftedConv_zpow_log {n : ℤ} {r₁ r₂ : ℂ} (hr₁ : r₁.re < -1) {Q : ℤ}
    (hQ : Q ≤ -2) (hr₂ : r₂.re + (Q : ℝ) < -1) :
    Summable (fun p : ShiftedConvPair n ↦
      intSigma r₁ p.fst * intSigma r₂ p.snd * (p.snd : ℂ) ^ Q * (Real.log |(p.snd : ℝ)| : ℂ)) :=
  ((summable_shiftedConv_and_unfold (n := n)
    (w := fun k ↦ (k : ℂ) ^ Q * (Real.log |(k : ℝ)| : ℂ))
    hr₁ (norm_zpow_log_even Q) (summable_log_unfold_pair hQ hr₂)).2).congr fun _ ↦ by ring

/-- Absolute summability of the 4th (off-divisor scale-logarithm) outer sum in Theorem 1.2. -/
theorem summable_logOffDivisorScaleTerm {n : ℤ} {r₁ r₂ : ℂ} (hr₁ : r₁.re < -1)
    {Q : ℤ} (hQ : Q ≤ -2) (hr₂ : r₂.re + (Q : ℝ) < -1) :
    Summable (fun d : ℕ+ ↦ if ¬ ((d : ℕ) : ℤ) ∣ n then
      ((d : ℕ) : ℂ) ^ r₁ * ∑' c : ℕ+, if (Nat.gcd (c : ℕ) (d : ℕ) : ℤ) ∣ n then
        ((c : ℕ) : ℂ) ^ r₂ * (scaleV (c : ℕ) (d : ℕ) : ℂ) ^ Q *
          (Real.log (scaleV (c : ℕ) (d : ℕ)) : ℂ) *
          ∑' m : ℤ, (((m : ℝ) + shiftU n (c : ℕ) (d : ℕ) : ℝ) : ℂ) ^ Q
        else 0
      else 0) := by
  set M : ℝ := 1 + (2 : ℝ) ^ (1 - Q) * (∑' k : ℕ+, ((k : ℕ) : ℝ) ^ Q)
  set S₁ : ℝ := ∑' c : ℕ+, ((c : ℕ) : ℝ) ^ (r₂.re + (Q : ℝ)) * Real.log (c : ℕ)
  set S₀ : ℝ := ∑' c : ℕ+, ((c : ℕ) : ℝ) ^ (r₂.re + (Q : ℝ))
  have hS₁ := summable_pnat_rpow_mul_log_of_lt_neg_one hr₂
  have hS₀ := summable_pnat_rpow_of_lt_neg_one hr₂
  refine Summable.of_norm_bounded (((summable_pnat_rpow_of_lt_neg_one hr₁).mul_left (M * S₁)).add
    ((summable_pnat_rpow_mul_log_of_lt_neg_one hr₁).mul_left (M * S₀))) fun d ↦ ?_
  by_cases hndvd : ¬ ((d : ℕ) : ℤ) ∣ n
  · rw [ite_eq_left hndvd, norm_mul, Complex.norm_natCast_cpow_of_pos d.pos]
    have hdom_c := (hS₁.add (hS₀.mul_left (Real.log (d : ℕ)))).mul_left M
    have hnorm_sum := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (norm_scaleV_term_le d.pos hndvd hQ) hdom_c
    have htsum_le := (norm_tsum_le_tsum_norm hnorm_sum).trans <|
      (hnorm_sum.tsum_le_tsum (norm_scaleV_term_le d.pos hndvd hQ) hdom_c).trans_eq <| by
        rw [tsum_mul_left, hS₁.tsum_add (hS₀.mul_left _), tsum_mul_left]
    calc ((d : ℕ) : ℝ) ^ r₁.re * ‖_‖
        ≤ ((d : ℕ) : ℝ) ^ r₁.re * (M * (S₁ + Real.log (d : ℕ) * S₀)) :=
          mul_le_mul_of_nonneg_left htsum_le (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      _ = (M * S₁) * ((d : ℕ) : ℝ) ^ r₁.re +
            (M * S₀) * (((d : ℕ) : ℝ) ^ r₁.re * Real.log (d : ℕ)) := by ring
  · rw [ite_eq_right hndvd, norm_zero]
    have : 0 ≤ ∑' k : ℕ+, ((k : ℕ) : ℝ) ^ Q := tsum_nonneg fun _ ↦ zpow_nonneg (Nat.cast_nonneg _) _
    have : 0 ≤ M := by positivity
    have : 0 ≤ S₁ := tsum_nonneg fun c ↦ mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      (Real.log_nonneg (by exact_mod_cast c.pos))
    have : 0 ≤ S₀ := tsum_nonneg fun _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _
    have : 0 ≤ ((d : ℕ) : ℝ) ^ r₁.re := Real.rpow_nonneg (Nat.cast_nonneg _) _
    have : 0 ≤ Real.log (d : ℕ) := Real.log_nonneg (by exact_mod_cast d.pos)
    positivity

private lemma summable_outer_diophantine_zpow_log {n : ℤ} {r₁ r₂ : ℂ} (hr₁ : r₁.re < -1)
    {Q : ℤ} (hQ : Q ≤ -2) (hr₂ : r₂.re + (Q : ℝ) < -1) :
    Summable (fun d : ℕ+ ↦ ((d : ℕ) : ℂ) ^ r₁ *
      ∑' c : ℕ+, ((c : ℕ) : ℂ) ^ r₂ *
        diophantineSum n (c : ℕ) (d : ℕ) (fun k ↦ (k : ℂ) ^ Q * (Real.log |(k : ℝ)| : ℂ))) := by
  have hF := (summable_shiftedConv_and_unfold (n := n)
    (w := fun k ↦ (k : ℂ) ^ Q * (Real.log |(k : ℝ)| : ℂ))
    hr₁ (norm_zpow_log_even Q) (summable_log_unfold_pair hQ hr₂)).1
  refine (((hF.hasSum.sigma (fun d ↦ (hF.sigma_factor d).hasSum)).summable).mul_left
    ((-1 : ℂ) ^ Q)).congr fun d ↦ ?_
  have hFd := hF.sigma_factor d
  rw [hFd.tsum_sigma' (fun c ↦ hFd.sigma_factor c), ← tsum_mul_left]
  have hstep : ∀ c : ℕ+, (-1 : ℂ) ^ Q * (∑' p : DiophantinePair n (c : ℕ) (d : ℕ),
      ((d : ℕ) : ℂ) ^ r₁ * ((c : ℕ) : ℂ) ^ r₂ *
        (((-(p.b * ((c : ℕ) : ℤ)) : ℤ) : ℂ) ^ Q *
          (Real.log |((-(p.b * ((c : ℕ) : ℤ)) : ℤ) : ℝ)| : ℂ))) =
      ((d : ℕ) : ℂ) ^ r₁ * (((c : ℕ) : ℂ) ^ r₂ *
        diophantineSum n (c : ℕ) (d : ℕ) (fun k ↦ (k : ℂ) ^ Q * (Real.log |(k : ℝ)| : ℂ))) := by
    intro c
    rw [tsum_mul_left, ← diophantineSum_def (f := fun k ↦ ((-k : ℤ) : ℂ) ^ Q *
      (Real.log |((-k : ℤ) : ℝ)| : ℂ)), diophantineSum_zpow_log_neg]
    linear_combination (((d : ℕ) : ℂ) ^ r₁ * ((c : ℕ) : ℂ) ^ r₂ *
      diophantineSum n (c : ℕ) (d : ℕ) (fun k ↦ (k : ℂ) ^ Q * (Real.log |(k : ℝ)| : ℂ))) *
      neg_one_zpow_sq Q
  simp_rw [hstep, tsum_mul_left]

private lemma off_divisor_split_term {n : ℤ} (hn : n ≠ 0) {r₁ r₂ : ℂ} {Q : ℤ} (hQ : Q ≤ -2)
    (hr₂ : r₂.re + (Q : ℝ) < -1) {d : ℕ+} (hndvd : ¬ ((d : ℕ) : ℤ) ∣ n) :
    ((d : ℕ) : ℂ) ^ r₁ * (∑' c : ℕ+, ((c : ℕ) : ℂ) ^ r₂ *
        diophantineSum n (c : ℕ) (d : ℕ) (fun k ↦ (k : ℂ) ^ Q * (Real.log |(k : ℝ)| : ℂ))) -
      ((d : ℕ) : ℂ) ^ r₁ *
        ((-1 : ℂ) ^ (Q + 1) * intSigma r₂ n * (n : ℂ) ^ Q * (Real.log |(n : ℝ)| : ℂ)) =
    ((d : ℕ) : ℂ) ^ r₁ * (∑' c : ℕ+, if (Nat.gcd (c : ℕ) (d : ℕ) : ℤ) ∣ n then
        ((c : ℕ) : ℂ) ^ r₂ * (scaleV (c : ℕ) (d : ℕ) : ℂ) ^ Q *
          (Real.log (scaleV (c : ℕ) (d : ℕ)) : ℂ) *
          ∑' m : ℤ, (((m : ℝ) + shiftU n (c : ℕ) (d : ℕ) : ℝ) : ℂ) ^ Q
        else 0) +
      ((d : ℕ) : ℂ) ^ (r₁ + r₂ + 2 * (Q : ℂ)) *
        ∑ c' ∈ (Finset.Icc 1 (d : ℕ)).filter (fun c' ↦ (Nat.gcd c' (d : ℕ) : ℤ) ∣ n),
          (HurwitzZeta.complexHurwitzZeta (-r₂ - (Q : ℂ)) (((c' : ℕ) : ℂ) / ((d : ℕ) : ℂ)) /
            ((Nat.gcd c' (d : ℕ) : ℕ) : ℂ) ^ Q) *
            ∑' m : ℤ, (((m : ℝ) + shiftU n c' (d : ℕ) : ℝ) : ℂ) ^ Q *
              (Real.log |(m : ℝ) + shiftU n c' (d : ℕ)| : ℂ) := by
  rw [tsum_pnat_cpow_mul_diophantineSum_zpow_log_of_not_dvd hn d.pos hndvd hQ hr₂,
    show ∀ a b c x y : ℂ, a * (b + c + x * y) - a * b = a * c + (a * x) * y from
      fun _ _ _ _ _ ↦ by ring, ← cpow_add _ _ (Nat.cast_ne_zero.mpr d.ne_zero), add_assoc]

/-- Absolute summability of the 5th (off-divisor Hurwitz-logarithm) outer sum in Theorem 1.2. -/
theorem summable_logOffDivisorHurwitzTerm {n : ℤ} (hn : n ≠ 0) {r₁ r₂ : ℂ} (hr₁ : r₁.re < -1)
    {Q : ℤ} (hQ : Q ≤ -2) (hr₂ : r₂.re + (Q : ℝ) < -1) :
    Summable (fun d : ℕ+ ↦ if ¬ ((d : ℕ) : ℤ) ∣ n then
      ((d : ℕ) : ℂ) ^ (r₁ + r₂ + 2 * (Q : ℂ)) *
        ∑ c' ∈ (Finset.Icc 1 (d : ℕ)).filter (fun c' ↦ (Nat.gcd c' (d : ℕ) : ℤ) ∣ n),
          (HurwitzZeta.complexHurwitzZeta (-r₂ - (Q : ℂ)) (((c' : ℕ) : ℂ) / ((d : ℕ) : ℂ)) /
            ((Nat.gcd c' (d : ℕ) : ℕ) : ℂ) ^ Q) *
            ∑' m : ℤ, (((m : ℝ) + shiftU n c' (d : ℕ) : ℝ) : ℂ) ^ Q *
              (Real.log |(m : ℝ) + shiftU n c' (d : ℕ)| : ℂ)
      else 0) := by
  have hT₁ := (summable_pnat_cpow_of_re_lt_neg_one hr₁).mul_right
    ((-1 : ℂ) ^ (Q + 1) * intSigma r₂ n * (n : ℂ) ^ Q * (Real.log |(n : ℝ)| : ℂ))
  have hG := summable_ite_of_summable (p := fun d : ℕ+ ↦ ¬ ((d : ℕ) : ℤ) ∣ n)
    ((summable_outer_diophantine_zpow_log (n := n) hr₁ hQ hr₂).sub hT₁)
  refine (hG.sub (summable_logOffDivisorScaleTerm (n := n) hr₁ hQ hr₂)).congr fun d ↦ ?_
  by_cases hndvd : ¬ ((d : ℕ) : ℤ) ∣ n
  · rw [ite_eq_left hndvd, ite_eq_left hndvd, ite_eq_left hndvd,
      off_divisor_split_term hn hQ hr₂ hndvd]; ring
  · rw [ite_eq_right hndvd, ite_eq_right hndvd, ite_eq_right hndvd, sub_zero]

/-- **Theorem 1.2 exact 5-term evaluation** (`\eqref{eq:target_sum2}`, with corrected
$\partial_{t_1} - \partial_{t_2}$ sign, explicit off-divisor $c$-sum, and inner
$\gcd(c', d)^{-Q}$). -/
theorem shiftedConv_zpow_log_eq {n : ℤ} (hn : n ≠ 0) {r₁ r₂ : ℂ} (hr₁ : r₁.re < -1)
    {Q : ℤ} (hQ : Q ≤ -2) (hr₂ : r₂.re + (Q : ℝ) < -1) :
    (∑' p : ShiftedConvPair n,
        intSigma r₁ p.fst * intSigma r₂ p.snd * (p.snd : ℂ) ^ Q * (Real.log |(p.snd : ℝ)| : ℂ)) =
      -riemannZeta (-r₁) * intSigma r₂ n * (n : ℂ) ^ Q * (Real.log |(n : ℝ)| : ℂ) +
      2 * (-1 : ℂ) ^ Q * evenDelta Q * riemannZeta (-(Q : ℂ)) *
        (∑ d ∈ n.natAbs.divisors,
          (d : ℂ) ^ ((Q : ℂ) + r₁) * gcdDirichletLogDiff d (r₂ + (Q : ℂ)) (-(Q : ℂ))) +
      2 * (-1 : ℂ) ^ Q * evenDelta Q *
        (∑ d ∈ n.natAbs.divisors,
          (d : ℂ) ^ ((Q : ℂ) + r₁) *
            ((Real.log (d : ℝ) : ℂ) * riemannZeta (-(Q : ℂ)) - deriv riemannZeta (-(Q : ℂ))) *
            LSeries.gcdDirichletSeries d (r₂ + (Q : ℂ)) (-(Q : ℂ))) +
      (-1 : ℂ) ^ Q * (∑' d : ℕ+, if ¬ ((d : ℕ) : ℤ) ∣ n then
        ((d : ℕ) : ℂ) ^ r₁ * ∑' c : ℕ+, if (Nat.gcd (c : ℕ) (d : ℕ) : ℤ) ∣ n then
          ((c : ℕ) : ℂ) ^ r₂ * (scaleV (c : ℕ) (d : ℕ) : ℂ) ^ Q *
            (Real.log (scaleV (c : ℕ) (d : ℕ)) : ℂ) *
            ∑' m : ℤ, (((m : ℝ) + shiftU n (c : ℕ) (d : ℕ) : ℝ) : ℂ) ^ Q
          else 0
        else 0) +
      (-1 : ℂ) ^ Q * (∑' d : ℕ+, if ¬ ((d : ℕ) : ℤ) ∣ n then
        ((d : ℕ) : ℂ) ^ (r₁ + r₂ + 2 * (Q : ℂ)) *
          ∑ c' ∈ (Finset.Icc 1 (d : ℕ)).filter (fun c' ↦ (Nat.gcd c' (d : ℕ) : ℤ) ∣ n),
            (HurwitzZeta.complexHurwitzZeta (-r₂ - (Q : ℂ)) (((c' : ℕ) : ℂ) / ((d : ℕ) : ℂ)) /
              ((Nat.gcd c' (d : ℕ) : ℕ) : ℂ) ^ Q) *
              ∑' m : ℤ, (((m : ℝ) + shiftU n c' (d : ℕ) : ℝ) : ℂ) ^ Q *
                (Real.log |(m : ℝ) + shiftU n c' (d : ℕ)| : ℂ)
        else 0) := by
  let w : ℤ → ℂ := fun k ↦ (k : ℂ) ^ Q * (Real.log |(k : ℝ)| : ℂ)
  have hunfold := tsum_shiftedConv_eq_tsum_pnat_diophantineSum (n := n) (w := w) hr₁
    (norm_zpow_log_even Q) (summable_log_unfold_pair hQ hr₂)
  have hlhs : (∑' p : ShiftedConvPair n,
        intSigma r₁ p.fst * intSigma r₂ p.snd * (p.snd : ℂ) ^ Q * (Real.log |(p.snd : ℝ)| : ℂ)) =
      (-1 : ℂ) ^ Q * ∑' d : ℕ+, ((d : ℕ) : ℂ) ^ r₁ * ∑' c : ℕ+, ((c : ℕ) : ℂ) ^ r₂ *
        diophantineSum n (c : ℕ) (d : ℕ) w := by
    rw [show (fun p : ShiftedConvPair n ↦ intSigma r₁ p.fst * intSigma r₂ p.snd *
          (p.snd : ℂ) ^ Q * (Real.log |(p.snd : ℝ)| : ℂ)) =
        fun p ↦ intSigma r₁ p.fst * intSigma r₂ p.snd * w p.snd from funext fun _ ↦ by
          dsimp only [w]; ring, hunfold, ← tsum_mul_left]
    refine tsum_congr fun d ↦ ?_
    simp_rw [w, diophantineSum_zpow_log_neg, ← mul_assoc, mul_comm _ ((-1 : ℂ) ^ Q), mul_assoc,
      tsum_mul_left]; ring
  rw [hlhs]
  set K₁ : ℂ := (-1 : ℂ) ^ (Q + 1) * intSigma r₂ n * (n : ℂ) ^ Q * (Real.log |(n : ℝ)| : ℂ)
  let F : ℕ+ → ℂ := fun d ↦ ((d : ℕ) : ℂ) ^ r₁ * ∑' c : ℕ+, ((c : ℕ) : ℂ) ^ r₂ *
    diophantineSum n (c : ℕ) (d : ℕ) w
  let T₁ : ℕ+ → ℂ := fun d ↦ ((d : ℕ) : ℂ) ^ r₁ * K₁
  have hT₁ : Summable T₁ := (summable_pnat_cpow_of_re_lt_neg_one hr₁).mul_right K₁
  have hG : Summable (fun d : ℕ+ ↦ F d - T₁ d) :=
    (summable_outer_diophantine_zpow_log hr₁ hQ hr₂).sub hT₁
  have hsplit : (∑' d : ℕ+, F d) = (∑' d : ℕ+, T₁ d) + ∑' d : ℕ+, (F d - T₁ d) := by
    rw [← hT₁.tsum_add hG]; exact tsum_congr fun _ ↦ by ring
  change (-1 : ℂ) ^ Q * (∑' d : ℕ+, F d) = _
  rw [hsplit, tsum_pnat_eq_sum_divisors_add_not_dvd hn hG]
  have hT₁_eval : (-1 : ℂ) ^ Q * (∑' d : ℕ+, T₁ d) =
      -riemannZeta (-r₁) * intSigma r₂ n * (n : ℂ) ^ Q * (Real.log |(n : ℝ)| : ℂ) := by
    dsimp only [T₁, K₁]; rw [tsum_mul_right, tsum_pnat_cpow_eq_riemannZeta hr₁]
    linear_combination (riemannZeta (-r₁) * intSigma r₂ n * (n : ℂ) ^ Q *
      (Real.log |(n : ℝ)| : ℂ)) * neg_one_zpow_mul_succ Q
  have hdiv_eval :
      (-1 : ℂ) ^ Q * (∑ d ∈ n.natAbs.divisors.attach,
          (F ⟨d.1, Nat.pos_of_mem_divisors d.2⟩ - T₁ ⟨d.1, Nat.pos_of_mem_divisors d.2⟩)) =
      2 * (-1 : ℂ) ^ Q * evenDelta Q * riemannZeta (-(Q : ℂ)) *
        (∑ d ∈ n.natAbs.divisors,
          (d : ℂ) ^ ((Q : ℂ) + r₁) * gcdDirichletLogDiff d (r₂ + (Q : ℂ)) (-(Q : ℂ))) +
      2 * (-1 : ℂ) ^ Q * evenDelta Q *
        (∑ d ∈ n.natAbs.divisors,
          (d : ℂ) ^ ((Q : ℂ) + r₁) *
            ((Real.log (d : ℝ) : ℂ) * riemannZeta (-(Q : ℂ)) - deriv riemannZeta (-(Q : ℂ))) *
            LSeries.gcdDirichletSeries d (r₂ + (Q : ℂ)) (-(Q : ℂ))) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_attach n.natAbs.divisors]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    have hd_pos : 0 < d.1 := Nat.pos_of_mem_divisors d.2
    have hdn : (d.1 : ℤ) ∣ n := Int.ofNat_dvd_left.mpr (Nat.dvd_of_mem_divisors d.2)
    have hdp : (d.1 : ℂ) ^ ((Q : ℂ) + r₁) = (d.1 : ℂ) ^ r₁ * (d.1 : ℂ) ^ Q := by
      rw [cpow_add _ _ (Nat.cast_ne_zero.mpr hd_pos.ne'), cpow_intCast]; ring
    have hFT : F ⟨d.1, hd_pos⟩ - T₁ ⟨d.1, hd_pos⟩ =
        (d.1 : ℂ) ^ r₁ * (∑' c : ℕ+, ((c : ℕ) : ℂ) ^ r₂ *
            diophantineSum n (c : ℕ) d.1 (fun k ↦ (k : ℂ) ^ Q * (Real.log |(k : ℝ)| : ℂ))) -
          (d.1 : ℂ) ^ r₁ * K₁ := rfl
    rw [hFT, tsum_pnat_cpow_mul_diophantineSum_zpow_log_of_dvd hn hd_pos hdn hQ hr₂, hdp]
    dsimp only [K₁]; ring
  have hoff_eval :
      (∑' d : ℕ+, if ¬ ((d : ℕ) : ℤ) ∣ n then F d - T₁ d else 0) =
      (∑' d : ℕ+, if ¬ ((d : ℕ) : ℤ) ∣ n then
        ((d : ℕ) : ℂ) ^ r₁ * ∑' c : ℕ+, if (Nat.gcd (c : ℕ) (d : ℕ) : ℤ) ∣ n then
          ((c : ℕ) : ℂ) ^ r₂ * (scaleV (c : ℕ) (d : ℕ) : ℂ) ^ Q *
            (Real.log (scaleV (c : ℕ) (d : ℕ)) : ℂ) *
            ∑' m : ℤ, (((m : ℝ) + shiftU n (c : ℕ) (d : ℕ) : ℝ) : ℂ) ^ Q
          else 0
        else 0) +
      (∑' d : ℕ+, if ¬ ((d : ℕ) : ℤ) ∣ n then
        ((d : ℕ) : ℂ) ^ (r₁ + r₂ + 2 * (Q : ℂ)) *
          ∑ c' ∈ (Finset.Icc 1 (d : ℕ)).filter (fun c' ↦ (Nat.gcd c' (d : ℕ) : ℤ) ∣ n),
            (HurwitzZeta.complexHurwitzZeta (-r₂ - (Q : ℂ)) (((c' : ℕ) : ℂ) / ((d : ℕ) : ℂ)) /
              ((Nat.gcd c' (d : ℕ) : ℕ) : ℂ) ^ Q) *
              ∑' m : ℤ, (((m : ℝ) + shiftU n c' (d : ℕ) : ℝ) : ℂ) ^ Q *
                (Real.log |(m : ℝ) + shiftU n c' (d : ℕ)| : ℂ)
        else 0) := by
    rw [← (summable_logOffDivisorScaleTerm (n := n) hr₁ hQ hr₂).tsum_add
      (summable_logOffDivisorHurwitzTerm hn hr₁ hQ hr₂)]
    refine tsum_congr fun d ↦ ?_
    by_cases hndvd : ¬ ((d : ℕ) : ℤ) ∣ n
    · rw [ite_eq_left hndvd, ite_eq_left hndvd, ite_eq_left hndvd]
      exact off_divisor_split_term hn hQ hr₂ hndvd
    · rw [ite_eq_right hndvd, ite_eq_right hndvd, ite_eq_right hndvd, add_zero]
  linear_combination hT₁_eval + hdiv_eval + (-1 : ℂ) ^ Q * hoff_eval

/-- Counterexample witness for the printed $+\partial/\partial t_2$ sign in Theorem 1.2 Eq. (1.7)
at `(n, r₁, r₂, Q) = (2, -2, -1, -2)`. -/
theorem shiftedConv_zpow_log_ne_printed_add_sign :
    (∑' p : ShiftedConvPair 2,
        intSigma (-2) p.fst * intSigma (-1) p.snd * (p.snd : ℂ) ^ (-2 : ℤ) *
          (Real.log |(p.snd : ℝ)| : ℂ)) ≠
      -riemannZeta (-(-2 : ℂ)) * intSigma (-1) 2 * (2 : ℂ) ^ (-2 : ℤ) *
        (Real.log |(2 : ℝ)| : ℂ) +
      2 * (-1 : ℂ) ^ (-2 : ℤ) * evenDelta (-2) * riemannZeta (-((-2 : ℤ) : ℂ)) *
        (∑ d ∈ (2 : ℤ).natAbs.divisors, (d : ℂ) ^ (((-2 : ℤ) : ℂ) + (-2 : ℂ)) *
          (deriv (fun w ↦ LSeries.gcdDirichletSeries d w (-((-2 : ℤ) : ℂ)))
              ((-1 : ℂ) + ((-2 : ℤ) : ℂ)) +
            deriv (fun w ↦ LSeries.gcdDirichletSeries d ((-1 : ℂ) + ((-2 : ℤ) : ℂ)) w)
              (-((-2 : ℤ) : ℂ)))) +
      2 * (-1 : ℂ) ^ (-2 : ℤ) * evenDelta (-2) *
        (∑ d ∈ (2 : ℤ).natAbs.divisors,
          (d : ℂ) ^ (((-2 : ℤ) : ℂ) + (-2 : ℂ)) *
            ((Real.log (d : ℝ) : ℂ) * riemannZeta (-((-2 : ℤ) : ℂ)) -
              deriv riemannZeta (-((-2 : ℤ) : ℂ))) *
            LSeries.gcdDirichletSeries d ((-1 : ℂ) + ((-2 : ℤ) : ℂ)) (-((-2 : ℤ) : ℂ))) +
      (-1 : ℂ) ^ (-2 : ℤ) * (∑' d : ℕ+, if ¬ ((d : ℕ) : ℤ) ∣ 2 then
        ((d : ℕ) : ℂ) ^ (-2 : ℂ) * ∑' c : ℕ+, if (Nat.gcd (c : ℕ) (d : ℕ) : ℤ) ∣ 2 then
          ((c : ℕ) : ℂ) ^ (-1 : ℂ) * (scaleV (c : ℕ) (d : ℕ) : ℂ) ^ (-2 : ℤ) *
            (Real.log (scaleV (c : ℕ) (d : ℕ)) : ℂ) *
            ∑' m : ℤ, (((m : ℝ) + shiftU 2 (c : ℕ) (d : ℕ) : ℝ) : ℂ) ^ (-2 : ℤ)
          else 0
        else 0) +
      (-1 : ℂ) ^ (-2 : ℤ) * (∑' d : ℕ+, if ¬ ((d : ℕ) : ℤ) ∣ 2 then
        ((d : ℕ) : ℂ) ^ ((-2 : ℂ) + (-1 : ℂ) + 2 * ((-2 : ℤ) : ℂ)) *
          ∑ c' ∈ (Finset.Icc 1 (d : ℕ)).filter (fun c' ↦ (Nat.gcd c' (d : ℕ) : ℤ) ∣ 2),
            (HurwitzZeta.complexHurwitzZeta (-(-1 : ℂ) - ((-2 : ℤ) : ℂ))
                (((c' : ℕ) : ℂ) / ((d : ℕ) : ℂ)) /
              ((Nat.gcd c' (d : ℕ) : ℕ) : ℂ) ^ (-2 : ℤ)) *
              ∑' m : ℤ, (((m : ℝ) + shiftU 2 c' (d : ℕ) : ℝ) : ℂ) ^ (-2 : ℤ) *
                (Real.log |(m : ℝ) + shiftU 2 c' (d : ℕ)| : ℂ)
        else 0) := by
  rw [shiftedConv_zpow_log_eq (by decide) (by norm_num) (by decide) (by norm_num)]
  intro heq
  have hnorm : ((-1 : ℂ) + ((-2 : ℤ) : ℂ)) = (-3 : ℂ) ∧ -((-2 : ℤ) : ℂ) = (2 : ℂ) ∧
      (((-2 : ℤ) : ℂ) + (-2 : ℂ)) = (-4 : ℂ) := by norm_num
  have hdiff_sum :
      (∑ d ∈ (2 : ℤ).natAbs.divisors, (d : ℂ) ^ (-4 : ℂ) *
          (deriv (fun w ↦ LSeries.gcdDirichletSeries d w 2) (-3) -
            deriv (fun w ↦ LSeries.gcdDirichletSeries d (-3) w) 2)) -
        (∑ d ∈ (2 : ℤ).natAbs.divisors, (d : ℂ) ^ (-4 : ℂ) *
          (deriv (fun w ↦ LSeries.gcdDirichletSeries d w 2) (-3) +
            deriv (fun w ↦ LSeries.gcdDirichletSeries d (-3) w) 2)) =
      -2 * (2 : ℂ) ^ (-4 : ℂ) * deriv (fun w ↦ LSeries.gcdDirichletSeries 2 (-3) w) 2 := by
    rw [show (2 : ℤ).natAbs.divisors = {1, 2} by decide, Finset.sum_pair (by decide),
      Finset.sum_pair (by decide),
      show deriv (fun w ↦ LSeries.gcdDirichletSeries 1 (-3) w) 2 = 0 by
        simp [LSeries.gcdDirichletSeries_one_left]]; norm_num; ring
  have hcoeff : 2 * (-1 : ℂ) ^ (-2 : ℤ) * evenDelta (-2) * riemannZeta 2 ≠ 0 := by
    rw [evenDelta_of_dvd (by decide)]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (zpow_ne_zero _ (by norm_num)))
      one_ne_zero) riemannZeta_two_ne_zero
  have hprod0 : (2 * (-1 : ℂ) ^ (-2 : ℤ) * evenDelta (-2) * riemannZeta 2) *
      (-2 * (2 : ℂ) ^ (-4 : ℂ) * deriv (fun w ↦ LSeries.gcdDirichletSeries 2 (-3) w) 2) = 0 := by
    rw [← hdiff_sum]; simp_rw [gcdDirichletLogDiff_def] at heq
    rw [hnorm.1, hnorm.2.1, hnorm.2.2] at heq; linear_combination heq
  have h2m4 : (2 : ℂ) ^ (-4 : ℂ) ≠ 0 := by
    rw [show (-4 : ℂ) = ((-4 : ℤ) : ℂ) by norm_num, cpow_intCast]
    exact zpow_ne_zero _ (by norm_num)
  exact deriv_gcdDirichletSeries_right_ne_zero
    ((mul_eq_zero.mp ((mul_eq_zero.mp hprod0).resolve_left hcoeff)).resolve_left
      (mul_ne_zero (by norm_num) h2m4))

end Papers.arxiv_2307_03144
