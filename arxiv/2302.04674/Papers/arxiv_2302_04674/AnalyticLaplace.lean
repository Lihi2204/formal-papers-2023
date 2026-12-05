module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yiheng Wei, Linlin Zhao, Xuan Zhao, Jinde
   Cao, "On some analytic properties of nabla tempered fractional calculus", arXiv:2302.04674
   (v1), https://arxiv.org/abs/2302.04674. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_04674.InitialTaylor
public import Papers.arxiv_2302_04674.NablaLaplace
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Analytic Nabla Laplace Series Confirmations and Joint Non-Vacuity

This module formalizes the term-by-term nabla Laplace series expansions and closed-form
confirmations for nabla-analytic exponentially tempered sequences from Section 3.3 of Yiheng Wei,
Linlin Zhao, Xuan Zhao, and Jinde Cao, *"On some analytic properties of nabla tempered fractional
calculus"* (`arXiv:2302.04674v1`, lines 1342--1380 of `TEquation.tex`), together with boundary-
prefactor and series-interchange counterexamples and a joint intended-domain non-vacuity witness.

## Main declarations

* `Papers.arxiv_2302_04674.nablaLaplace_risingPow_div_Gamma_inv_expWeight`,
  `Papers.arxiv_2302_04674.nablaLaplace_ascPochhammer_div_factorial_inv_expWeight`,
  `Papers.arxiv_2302_04674.hasSum_nablaLaplace_analytic`,
  `Papers.arxiv_2302_04674.nablaLaplace_expNablaDiff_analytic`,
  `Papers.arxiv_2302_04674.nablaLaplace_expGrunwaldNabla_analytic`,
  `Papers.arxiv_2302_04674.nablaLaplace_expRLNabla_analytic`,
  `Papers.arxiv_2302_04674.nablaLaplace_expCaputoNabla_analytic`: term-by-term nabla Laplace
  series expansions and closed-form confirmations for analytic exponentially tempered sequences.
* `Papers.arxiv_2302_04674.errata_eq3_100_missing_inv_one_sub_lam_counterexample`,
  `Papers.arxiv_2302_04674.errata_eq3_102_missing_inv_one_sub_lam_counterexample`,
  `Papers.arxiv_2302_04674.errata_eq3_100_analytic_interchange_counterexample`: counterexamples
  witnessing the omitted `(1 - \lambda)^{-1}` boundary prefactor and the divergence of the
  interchanged inverse-frequency series without majorant summability.
* `Papers.arxiv_2302_04674.intended_domain_joint_nonvacuity_witness`: concrete non-degenerate
  analytic sequence (`x(t) = (3 / 8)^t`, `\lambda = -1`, `n = 2`, `\alpha = 3 / 2`, `s = 3 / 2`)
  jointly inhabiting the paper's Taylor-analyticity, disk Laplace convergence, Fubini majorant,
  and weight-boundedness hypotheses.

## Source correspondence

* `TEquation.tex` (`arXiv:2302.04674v1`):
  - `\label{Eq3.100}`--`\label{Eq3.102}` (lines 1342--1380):
    `nablaLaplace_risingPow_div_Gamma_inv_expWeight`,
    `nablaLaplace_ascPochhammer_div_factorial_inv_expWeight`, `hasSum_nablaLaplace_analytic`,
    `nablaLaplace_expNablaDiff_analytic`, `nablaLaplace_expGrunwaldNabla_analytic`,
    `nablaLaplace_expRLNabla_analytic`, `nablaLaplace_expCaputoNabla_analytic`.

## Formalization Notes

* `\label{Eq3.100}`--`\label{Eq3.102}` (`TEquation.tex`, lines 1342--1380): interchanging the nabla
  Laplace sum `\sum_{j=1}^{+\infty}` with the initial nabla Taylor series `\sum_{i=0}^{+\infty}` of
  `(1 - \lambda)^{k - a} x(k)` requires convergence of the resulting inverse-frequency series (in
  addition to Taylor analyticity at `a` and disk Laplace convergence on `|z - 1| < r`): for
  `a = 0`, `\lambda = 0`, `x(t) = (3 / 4)^t`, `r = 4 / 3`, and `s = 1 / 4` (`|s - 1| = 3 / 4 < 1`),
  both `x` and `(1 - \lambda)^{k - a} x` satisfy `HasNablaTaylorSeriesAt` and `\mathscr{N}_0\{x\}`
  converges on `|z - 1| < 4 / 3`, yet the interchanged series in `\label{Eq3.100}`, and
  `\label{Eq3.102}` all diverge at `s = 1 / 4`; see
  `errata_eq3_100_analytic_interchange_counterexample`. The Fubini majorant hypothesis
  `Summable fun i ↦ |expNablaDiff a i lam x a| / (1 - ‖s - 1‖ / |1 - lam|) ^ i` justifies the
  term-by-term interchange.
* `\label{Eq3.100}` and `\label{Eq3.102}` (`TEquation.tex`, lines 1350 and 1377): in the final line
  of `\label{Eq3.100}`, the factor `\frac{1}{1 - \lambda}` from the preceding line is dropped and
  `[\nabla^{i,\lambda} x(k)]_{k=a}` is misprinted as untempered `[\nabla^i x(k)]_{k=a}`; similarly,
  the final line of `\label{Eq3.102}` drops `\frac{1}{1 - \lambda}` from the finite boundary sum
  (contradicting `\label{Eq3.91}` and `\label{Eq3.93}`). See
  `errata_eq3_100_missing_inv_one_sub_lam_counterexample` and
  `errata_eq3_102_missing_inv_one_sub_lam_counterexample`.
-/

public section

namespace Papers.arxiv_2302_04674

open DiscreteFractional Polynomial Filter

/-! ### Analytic nabla Taylor series confirmations of nabla Laplace transforms -/

private lemma one_sub_ofReal_ne_zero' {lam : ℝ} (hlam : lam ≠ 1) : (1 - (lam : ℂ)) ≠ 0 := by
  intro h0
  apply hlam
  have hre := congrArg Complex.re h0
  simp only [Complex.sub_re, Complex.one_re, Complex.ofReal_re, Complex.zero_re] at hre
  linarith

private lemma shifted_ratio_properties {lam : ℝ} (hlam : lam ≠ 1) {s : ℂ}
    (hs : ‖s - 1‖ < |1 - lam|) :
    let u : ℂ := (s - (lam : ℂ)) / (1 - (lam : ℂ))
    (1 - (lam : ℂ)) ≠ 0 ∧ u ≠ 0 ∧ ‖1 - u‖ < 1 ∧
      1 - u = (1 - s) / (1 - (lam : ℂ)) := by
  intro u
  have h1lam_pos : 0 < |1 - lam| := abs_pos.mpr (sub_ne_zero.mpr hlam.symm)
  have h1lam_c := one_sub_ofReal_ne_zero' hlam
  have hsub : 1 - u = (1 - s) / (1 - (lam : ℂ)) := by dsimp [u]; field_simp [h1lam_c]; ring
  have hnorm : ‖1 - u‖ = ‖s - 1‖ / |1 - lam| := by
    rw [hsub, norm_div, norm_sub_rev]
    congr 1
    rw [show (1 : ℂ) - (lam : ℂ) = ((1 - lam : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs]
  have hlt1 : ‖1 - u‖ < 1 := by rw [hnorm]; exact (div_lt_one h1lam_pos).mpr hs
  have hu_ne : u ≠ 0 := by
    intro hu0; rw [hu0, sub_zero, norm_one] at hlt1; exact lt_irrefl 1 hlt1
  exact ⟨h1lam_c, hu_ne, hlt1, hsub⟩

/-- Nabla Laplace transform of the exponentially tempered rising factorial power
`k ↦ (k - a)^{\overline{β}} / Γ(β + 1) * (expWeight a lam k)⁻¹` for `Γ(β + 1) ≠ 0`, `lam ≠ 1`,
and `‖s - 1‖ < |1 - lam|`. -/
theorem nablaLaplace_risingPow_div_Gamma_inv_expWeight {a β lam : ℝ}
    (hgam : Real.Gamma (β + 1) ≠ 0) (hlam : lam ≠ 1) {s : ℂ} (hs : ‖s - 1‖ < |1 - lam|) :
    nablaLaplaceSummable a
        (fun k ↦ Real.risingPow (k - a) β / Real.Gamma (β + 1) * (expWeight a lam k)⁻¹) s ∧
      nablaLaplace a
          (fun k ↦ Real.risingPow (k - a) β / Real.Gamma (β + 1) * (expWeight a lam k)⁻¹) s =
        (1 / (1 - (lam : ℂ))) *
          (1 / (((s - (lam : ℂ)) / (1 - (lam : ℂ))) ^ ((β + 1 : ℝ) : ℂ))) := by
  obtain ⟨h1lam_c, _, hu_lt1, hu_sub⟩ := shifted_ratio_properties hlam hs
  let u : ℂ := (s - (lam : ℂ)) / (1 - (lam : ℂ))
  obtain ⟨_, hbin⟩ := hasSum_binomial_one_sub (-(β + 1)) (u := u) hu_lt1
  have hmul := hbin.mul_left (1 / (1 - (lam : ℂ)))
  have hterm : ∀ j : ℕ,
      (1 - s) ^ j *
          (((Real.risingPow (a + ((j + 1 : ℕ) : ℝ) - a) β / Real.Gamma (β + 1) *
            (expWeight a lam (a + ((j + 1 : ℕ) : ℝ)))⁻¹) : ℝ) : ℂ) =
        (1 / (1 - (lam : ℂ))) *
          (((-1 : ℂ) ^ j * Ring.choose ((-(β + 1) : ℝ) : ℂ) j) * (1 - u) ^ j) := by
    intro j
    have hw : expWeight a lam (a + ((j + 1 : ℕ) : ℝ)) = (1 - lam) ^ (j + 1) := by
      simpa only [Int.cast_natCast, zpow_natCast] using
        expWeight_add_intCast a lam ((j + 1 : ℕ) : ℤ)
    have hrp : Real.risingPow (a + ((j + 1 : ℕ) : ℝ) - a) β / Real.Gamma (β + 1) =
        (-1 : ℝ) ^ j * Ring.choose (-(β + 1)) j := by
      rw [neg_one_pow_mul_choose_eq_multichoose, neg_neg,
        ← Real.risingPow_natCast_sub_one_div_Gamma hgam j]
      congr 2 <;> push_cast <;> ring
    have hch : Ring.choose ((-(β + 1) : ℝ) : ℂ) j =
        ((Ring.choose (-(β + 1)) j : ℝ) : ℂ) :=
      (Ring.map_choose Complex.ofRealHom (-(β + 1)) j).symm
    rw [hrp, hw, hu_sub, hch, div_pow, pow_succ]
    push_cast
    field_simp [h1lam_c]
  have hsum := hmul.congr_fun hterm
  refine ⟨(nablaLaplaceSummable_iff _ _ _).mpr hsum.summable, ?_⟩
  rw [nablaLaplace_def, hsum.tsum_eq]
  congr 1
  rw [show ((-(β + 1) : ℝ) : ℂ) = -((β + 1 : ℝ) : ℂ) by push_cast; ring,
    Complex.cpow_neg, one_div]

/-- Integer-order specialization of `nablaLaplace_risingPow_div_Gamma_inv_expWeight` for
`(ascPochhammer ℝ m).eval (k - a) / m! * (expWeight a lam k)⁻¹`. -/
theorem nablaLaplace_ascPochhammer_div_factorial_inv_expWeight (m : ℕ) {a lam : ℝ}
    (hlam : lam ≠ 1) {s : ℂ} (hs : ‖s - 1‖ < |1 - lam|) :
    nablaLaplaceSummable a
        (fun k ↦ (ascPochhammer ℝ m).eval (k - a) / (m.factorial : ℝ) *
          (expWeight a lam k)⁻¹) s ∧
      nablaLaplace a
          (fun k ↦ (ascPochhammer ℝ m).eval (k - a) / (m.factorial : ℝ) *
            (expWeight a lam k)⁻¹) s =
        (1 / (1 - (lam : ℂ))) *
          (1 / (((s - (lam : ℂ)) / (1 - (lam : ℂ))) ^ (m + 1))) := by
  have hgam : Real.Gamma ((m : ℝ) + 1) ≠ 0 := by
    rw [Real.Gamma_nat_eq_factorial]
    exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  obtain ⟨hsum, heq⟩ := nablaLaplace_risingPow_div_Gamma_inv_expWeight (a := a) hgam hlam hs
  have hcongr : ∀ k ∈ discreteRay (a + 1),
      (ascPochhammer ℝ m).eval (k - a) / (m.factorial : ℝ) * (expWeight a lam k)⁻¹ =
        Real.risingPow (k - a) (m : ℝ) / Real.Gamma ((m : ℝ) + 1) * (expWeight a lam k)⁻¹ := by
    intro k hk
    rcases (mem_discreteRay_iff (a + 1) k).mp hk with ⟨j, rfl⟩
    have hgk : Real.Gamma (a + 1 + (j : ℝ) - a) ≠ 0 := by
      rw [show a + 1 + (j : ℝ) - a = (j : ℝ) + 1 by ring, Real.Gamma_nat_eq_factorial]
      exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
    rw [ascPochhammer_eval_eq_risingPow hgk m, Real.Gamma_nat_eq_factorial]
  refine ⟨(nablaLaplaceSummable_congr hcongr s).mpr hsum, ?_⟩
  rw [nablaLaplace_congr hcongr s, heq]
  congr 2
  rw [show (((m : ℝ) + 1 : ℝ) : ℂ) = ((m + 1 : ℕ) : ℂ) by push_cast; ring, Complex.cpow_natCast]

private lemma hasSum_swap_of_summable_norm {F : ℕ → ℕ → ℂ} {A B : ℕ → ℂ}
    (hnorm : ∀ i, Summable fun j ↦ ‖F i j‖)
    (houter : Summable fun i ↦ ∑' j, ‖F i j‖)
    (hA : ∀ i, HasSum (fun j ↦ F i j) (A i))
    (hB : ∀ j, HasSum (fun i ↦ F i j) (B j)) :
    Summable B ∧ HasSum A (∑' j, B j) := by
  have hprod_norm : Summable (fun p : ℕ × ℕ ↦ ‖F p.1 p.2‖) :=
    (summable_prod_of_nonneg fun p ↦ norm_nonneg (F p.1 p.2)).mpr ⟨hnorm, houter⟩
  have hprod : Summable (fun p : ℕ × ℕ ↦ F p.1 p.2) := hprod_norm.of_norm
  have hsumA : HasSum A (∑' p : ℕ × ℕ, F p.1 p.2) :=
    HasSum.prod_fiberwise hprod.hasSum hA
  have hswap : HasSum (fun p : ℕ × ℕ ↦ F p.2 p.1) (∑' p : ℕ × ℕ, F p.1 p.2) :=
    ((Equiv.prodComm ℕ ℕ).hasSum_iff (f := fun p : ℕ × ℕ ↦ F p.1 p.2)).mpr hprod.hasSum
  have hsumB : HasSum B (∑' p : ℕ × ℕ, F p.1 p.2) :=
    HasSum.prod_fiberwise hswap hB
  exact ⟨hsumB.summable, hsumB.tsum_eq ▸ hsumA⟩

private lemma hasSum_risingPow_mul_pow_of_nonneg {β q : ℝ} (hβ : 0 ≤ β) (hq0 : 0 ≤ q)
    (hq1 : q < 1) :
    HasSum (fun j : ℕ ↦ Real.risingPow ((j : ℝ) + 1) β / Real.Gamma (β + 1) * q ^ j)
      ((1 - q) ^ (-(β + 1))) := by
  have h1q_pos : 0 < 1 - q := by linarith
  have hu_lt1 : ‖1 - ((1 - q : ℝ) : ℂ)‖ < 1 := by
    rw [show (1 : ℂ) - ((1 - q : ℝ) : ℂ) = (q : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_of_nonneg hq0]
    exact hq1
  obtain ⟨_, hbin⟩ := hasSum_binomial_one_sub (-(β + 1)) (u := ((1 - q : ℝ) : ℂ)) hu_lt1
  have hgam : Real.Gamma (β + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hre := Complex.hasSum_re hbin
  have hval : (((1 - q : ℝ) : ℂ) ^ ((-(β + 1) : ℝ) : ℂ)).re = (1 - q) ^ (-(β + 1)) := by
    rw [← Complex.ofReal_cpow h1q_pos.le, Complex.ofReal_re]
  rw [hval] at hre
  refine hre.congr_fun fun j ↦ ?_
  have hrp : Real.risingPow ((j : ℝ) + 1) β / Real.Gamma (β + 1) =
      (-1 : ℝ) ^ j * Ring.choose (-(β + 1)) j := by
    rw [neg_one_pow_mul_choose_eq_multichoose, neg_neg,
      ← Real.risingPow_natCast_sub_one_div_Gamma hgam j]
    congr 2; ring
  have hch : Ring.choose ((-(β + 1) : ℝ) : ℂ) j = ((Ring.choose (-(β + 1)) j : ℝ) : ℂ) :=
    (Ring.map_choose Complex.ofRealHom (-(β + 1)) j).symm
  rw [hrp, hch, show (1 : ℂ) - ((1 - q : ℝ) : ℂ) = (q : ℂ) by push_cast; ring]
  have hcast :
      ((-1 : ℂ) ^ j * ((Ring.choose (-(β + 1)) j : ℝ) : ℂ)) * (q : ℂ) ^ j =
        ((((-1 : ℝ) ^ j * Ring.choose (-(β + 1)) j * q ^ j : ℝ)) : ℂ) := by
    push_cast; ring
  rw [hcast, Complex.ofReal_re]

/-- Analytic series representation of `nablaLaplace a x s`: if `expWeight a lam * x` has a nabla
Taylor series at `a`, `lam ≠ 1`, `‖s - 1‖ < |1 - lam|`, and the majorant series
`∑_i |expNablaDiff a i lam x a| / (1 - ‖s - 1‖ / |1 - lam|) ^ i` converges, then `x` is
nabla-Laplace summable at `s` and its transform expands term-by-term in inverse powers of
`(s - lam) / (1 - lam)`. -/
theorem hasSum_nablaLaplace_analytic {a lam : ℝ} {x : ℝ → ℝ}
    (hz : HasNablaTaylorSeriesAt a (fun k ↦ expWeight a lam k * x k))
    (hlam : lam ≠ 1) {s : ℂ} (hs : ‖s - 1‖ < |1 - lam|)
    (hsum : Summable fun i : ℕ ↦
      |expNablaDiff a i lam x a| / (1 - ‖s - 1‖ / |1 - lam|) ^ i) :
    nablaLaplaceSummable a x s ∧
      HasSum (fun i : ℕ ↦
        (1 / (1 - (lam : ℂ))) *
          (1 / (((s - (lam : ℂ)) / (1 - (lam : ℂ))) ^ (i + 1))) *
          (expNablaDiff a i lam x a : ℂ))
        (nablaLaplace a x s) := by
  have h1lam_pos : 0 < |1 - lam| := abs_pos.mpr (sub_ne_zero.mpr hlam.symm)
  let q : ℝ := ‖s - 1‖ / |1 - lam|
  have hq0 : 0 ≤ q := div_nonneg (norm_nonneg _) h1lam_pos.le
  have hq1 : q < 1 := (div_lt_one h1lam_pos).mpr hs
  have h1q_pos : 0 < 1 - q := by linarith
  let F : ℕ → ℕ → ℂ := fun i j ↦
    (1 - s) ^ j *
      ((((ascPochhammer ℝ i).eval (a + ((j + 1 : ℕ) : ℝ) - a) / (i.factorial : ℝ) *
        (expWeight a lam (a + ((j + 1 : ℕ) : ℝ)))⁻¹ *
        expNablaDiff a i lam x a : ℝ)) : ℂ)
  have hF_norm_eq : ∀ i j : ℕ,
      ‖F i j‖ =
        (|1 - lam|⁻¹ * |expNablaDiff a i lam x a|) *
          (Real.risingPow ((j : ℝ) + 1) (i : ℝ) / Real.Gamma ((i : ℝ) + 1) * q ^ j) := by
    intro i j
    have hw : expWeight a lam (a + ((j + 1 : ℕ) : ℝ)) = (1 - lam) ^ (j + 1) := by
      simpa only [Int.cast_natCast, zpow_natCast] using
        expWeight_add_intCast a lam ((j + 1 : ℕ) : ℤ)
    have hgk : Real.Gamma ((j : ℝ) + 1) ≠ 0 := by
      rw [Real.Gamma_nat_eq_factorial]; exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
    have hrp_nonneg : 0 ≤ Real.risingPow ((j : ℝ) + 1) (i : ℝ) / Real.Gamma ((i : ℝ) + 1) := by
      rw [Real.risingPow_def]
      exact div_nonneg (div_nonneg (Real.Gamma_pos_of_pos (by positivity)).le
        (Real.Gamma_pos_of_pos (by positivity)).le) (Real.Gamma_pos_of_pos (by positivity)).le
    dsimp only [F]
    rw [norm_mul, norm_pow, norm_sub_rev, Complex.norm_real, Real.norm_eq_abs,
      show a + ((j + 1 : ℕ) : ℝ) - a = (j : ℝ) + 1 by push_cast; ring,
      ascPochhammer_eval_eq_risingPow hgk i, ← Real.Gamma_nat_eq_factorial, hw,
      abs_mul, abs_mul, abs_of_nonneg hrp_nonneg, abs_inv, abs_pow, pow_succ, mul_inv]
    dsimp only [q]
    rw [div_pow]
    field_simp [pow_ne_zero j h1lam_pos.ne']
  have hF_hasSum_norm : ∀ i : ℕ,
      HasSum (fun j : ℕ ↦ ‖F i j‖)
        ((|1 - lam|⁻¹ * (1 - q)⁻¹) * (|expNablaDiff a i lam x a| / (1 - q) ^ i)) := by
    intro i
    have hrow := (hasSum_risingPow_mul_pow_of_nonneg (Nat.cast_nonneg i) hq0 hq1).mul_left
      (|1 - lam|⁻¹ * |expNablaDiff a i lam x a|)
    have hrhs : (|1 - lam|⁻¹ * |expNablaDiff a i lam x a|) * (1 - q) ^ (-((i : ℝ) + 1)) =
        (|1 - lam|⁻¹ * (1 - q)⁻¹) * (|expNablaDiff a i lam x a| / (1 - q) ^ i) := by
      rw [show -((i : ℝ) + 1) = -(((i + 1 : ℕ) : ℝ)) by push_cast; ring,
        Real.rpow_neg h1q_pos.le, Real.rpow_natCast, pow_succ, mul_inv]
      ring
    rw [hrhs] at hrow
    exact hrow.congr_fun fun j ↦ hF_norm_eq i j
  have hnorm : ∀ i, Summable fun j ↦ ‖F i j‖ := fun i ↦ (hF_hasSum_norm i).summable
  have houter : Summable fun i ↦ ∑' j, ‖F i j‖ :=
    (hsum.mul_left (|1 - lam|⁻¹ * (1 - q)⁻¹)).congr fun i ↦ (hF_hasSum_norm i).tsum_eq.symm
  have hA : ∀ i : ℕ, HasSum (fun j : ℕ ↦ F i j)
      ((1 / (1 - (lam : ℂ))) *
        (1 / (((s - (lam : ℂ)) / (1 - (lam : ℂ))) ^ (i + 1))) *
        (expNablaDiff a i lam x a : ℂ)) := by
    intro i
    let g : ℝ → ℝ := fun k ↦
      (ascPochhammer ℝ i).eval (k - a) / (i.factorial : ℝ) * (expWeight a lam k)⁻¹
    obtain ⟨hsum_i, heq_i⟩ :=
      nablaLaplace_ascPochhammer_div_factorial_inv_expWeight i (a := a) hlam hs
    have hi : HasSum (fun j : ℕ ↦
        (1 - s) ^ j * ((g (a + ((j + 1 : ℕ) : ℝ)) : ℝ) : ℂ) * (expNablaDiff a i lam x a : ℂ))
        (nablaLaplace a g s * (expNablaDiff a i lam x a : ℂ)) := by
      rw [nablaLaplace_def]
      exact ((nablaLaplaceSummable_iff a g s).mp hsum_i).hasSum.mul_right _
    rw [heq_i] at hi
    exact hi.congr_fun fun j ↦ by dsimp only [F, g]; push_cast; ring
  have hB : ∀ j : ℕ, HasSum (fun i : ℕ ↦ F i j)
      ((1 - s) ^ j * ((x (a + ((j + 1 : ℕ) : ℝ)) : ℝ) : ℂ)) := by
    intro j
    have hk_j : a + ((j + 1 : ℕ) : ℝ) ∈ discreteRay (a + 1) := ⟨j, by push_cast; ring⟩
    have hw_j : expWeight a lam (a + ((j + 1 : ℕ) : ℝ)) ≠ 0 :=
      expWeight_ne_zero_of_mem_discreteGrid hlam (discreteRay_succ_subset_discreteGrid a hk_j)
    have hwa : expWeight a lam a ≠ 0 := by rw [expWeight_self]; exact one_ne_zero
    have htay := hasSum_tempered_nablaTaylor_zero hz hwa hw_j hk_j
    have hc := (Complex.hasSum_ofReal.mpr htay).mul_left ((1 - s) ^ j)
    refine hc.congr_fun fun i ↦ ?_
    dsimp only [F]
    rw [expNablaDiff_def, expWeight_self, one_div]
  obtain ⟨hB_sum, hA_sum⟩ := hasSum_swap_of_summable_norm hnorm houter hA hB
  exact ⟨(nablaLaplaceSummable_iff a x s).mpr hB_sum, by rw [nablaLaplace_def]; exact hA_sum⟩

/-- Analytic confirmation of the `expNablaDiff` nabla Laplace transform: term-by-term series
identity and closed form with initial values `expNablaDiff a i lam x a` and prefactor
`1 / (1 - lam)`. -/
theorem nablaLaplace_expNablaDiff_analytic (n : ℕ) {a lam : ℝ} {x : ℝ → ℝ}
    (hz : HasNablaTaylorSeriesAt a (fun k ↦ expWeight a lam k * x k))
    (hlam : lam ≠ 1) {s : ℂ} (hs : ‖s - 1‖ < |1 - lam|)
    (hsum : Summable fun i : ℕ ↦
      |expNablaDiff a i lam x a| / (1 - ‖s - 1‖ / |1 - lam|) ^ i) :
    nablaLaplaceSummable a (expNablaDiff a n lam x) s ∧
      HasSum (fun m : ℕ ↦
        (1 / (1 - (lam : ℂ))) *
          (1 / (((s - (lam : ℂ)) / (1 - (lam : ℂ))) ^ (m + 1))) *
          (expNablaDiff a (m + n) lam x a : ℂ))
        (nablaLaplace a (expNablaDiff a n lam x) s) ∧
      nablaLaplace a (expNablaDiff a n lam x) s =
        (((s - (lam : ℂ)) / (1 - (lam : ℂ))) ^ n) * nablaLaplace a x s -
          (1 / (1 - (lam : ℂ))) *
            ∑ i ∈ Finset.range n,
              ((s - (lam : ℂ)) / (1 - (lam : ℂ))) ^ (n - i - 1) *
                (expNablaDiff a i lam x a : ℂ) := by
  obtain ⟨hx_sum, hx_hasSum⟩ := hasSum_nablaLaplace_analytic hz hlam hs hsum
  obtain ⟨hd_sum, hd_eq⟩ := nablaLaplace_expNablaDiff_of_summable n hlam hx_sum
  obtain ⟨_, hu_ne, _, _⟩ := shifted_ratio_properties hlam hs
  let u : ℂ := (s - (lam : ℂ)) / (1 - (lam : ℂ))
  refine ⟨hd_sum, ?_, hd_eq⟩
  have hshift := (hasSum_nat_add_iff' n).mpr (hx_hasSum.mul_left (u ^ n))
  have hhead :
      (∑ i ∈ Finset.range n,
        u ^ n * ((1 / (1 - (lam : ℂ))) * (1 / (u ^ (i + 1))) *
          (expNablaDiff a i lam x a : ℂ))) =
        (1 / (1 - (lam : ℂ))) *
          ∑ i ∈ Finset.range n, u ^ (n - i - 1) * (expNablaDiff a i lam x a : ℂ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi' : i + 1 ≤ n := Finset.mem_range.mp hi
    have hpow : u ^ n = u ^ (n - i - 1) * u ^ (i + 1) := by
      rw [← pow_add, show n - i - 1 + (i + 1) = n by omega]
    have hui : u ^ (i + 1) ≠ 0 := pow_ne_zero (i + 1) hu_ne
    rw [hpow]
    field_simp [hui]
  rw [hhead, ← hd_eq] at hshift
  refine hshift.congr_fun fun m ↦ ?_
  have hpow : u ^ (m + n + 1) = u ^ n * u ^ (m + 1) := by
    rw [← pow_add, show n + (m + 1) = m + n + 1 by omega]
  have hun : u ^ n ≠ 0 := pow_ne_zero n hu_ne
  have hum : u ^ (m + 1) ≠ 0 := pow_ne_zero (m + 1) hu_ne
  change (1 / (1 - (lam : ℂ))) * (1 / (u ^ (m + 1))) * (expNablaDiff a (m + n) lam x a : ℂ) =
    u ^ n * ((1 / (1 - (lam : ℂ))) * (1 / (u ^ (m + n + 1))) *
      (expNablaDiff a (m + n) lam x a : ℂ))
  rw [hpow]
  field_simp [hun, hum]

/-- Analytic confirmation of the `expGrunwaldNabla` nabla Laplace transform for `α ∉ posInts`:
term-by-term series identity and closed form `((s - lam) / (1 - lam)) ^ α * nablaLaplace a x s`. -/
theorem nablaLaplace_expGrunwaldNabla_analytic {a α lam : ℝ} (hα : α ∉ posInts) {x : ℝ → ℝ}
    (hz : HasNablaTaylorSeriesAt a (fun k ↦ expWeight a lam k * x k))
    (hlam : lam ≠ 1) {s : ℂ} (hs : ‖s - 1‖ < |1 - lam|)
    (hsum : Summable fun i : ℕ ↦
      |expNablaDiff a i lam x a| / (1 - ‖s - 1‖ / |1 - lam|) ^ i) :
    nablaLaplaceSummable a (expGrunwaldNabla a α lam x) s ∧
      HasSum (fun i : ℕ ↦
        (1 / (1 - (lam : ℂ))) *
          (1 / (((s - (lam : ℂ)) / (1 - (lam : ℂ))) ^ (((i : ℝ) - α + 1 : ℝ) : ℂ))) *
          (expNablaDiff a i lam x a : ℂ))
        (nablaLaplace a (expGrunwaldNabla a α lam x) s) ∧
      nablaLaplace a (expGrunwaldNabla a α lam x) s =
        (((s - (lam : ℂ)) / (1 - (lam : ℂ))) ^ (α : ℂ)) * nablaLaplace a x s := by
  have h1lam_pos : 0 < |1 - lam| := abs_pos.mpr (sub_ne_zero.mpr hlam.symm)
  obtain ⟨_, hu_ne, _, _⟩ := shifted_ratio_properties hlam hs
  let u : ℂ := (s - (lam : ℂ)) / (1 - (lam : ℂ))
  let q : ℝ := ‖s - 1‖ / |1 - lam|
  have hq0 : 0 ≤ q := div_nonneg (norm_nonneg _) h1lam_pos.le
  have hq1 : q < 1 := (div_lt_one h1lam_pos).mpr hs
  have h1q_pos : 0 < 1 - q := by linarith
  let F : ℕ → ℕ → ℂ := fun i j ↦
    (1 - s) ^ j *
      (((Real.risingPow (a + ((j + 1 : ℕ) : ℝ) - a) ((i : ℝ) - α) /
        Real.Gamma ((i : ℝ) - α + 1) *
        (expWeight a lam (a + ((j + 1 : ℕ) : ℝ)))⁻¹ *
        expNablaDiff a i lam x a : ℝ)) : ℂ)
  have hnorm_row : ∀ i : ℕ, Summable fun j : ℕ ↦ ‖F i j‖ := by
    intro i
    have hgam_i := gamma_sub_add_one_ne_zero_of_notMem_posInts hα i
    have hu_q : ‖1 - ((1 - q : ℝ) : ℂ)‖ < 1 := by
      rw [show (1 : ℂ) - ((1 - q : ℝ) : ℂ) = (q : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_of_nonneg hq0]
      exact hq1
    obtain ⟨hbin_norm, _⟩ := hasSum_binomial_one_sub (-((i : ℝ) - α + 1))
      (u := ((1 - q : ℝ) : ℂ)) hu_q
    refine (hbin_norm.mul_left (|1 - lam|⁻¹ * |expNablaDiff a i lam x a|)).congr fun j ↦ ?_
    have hw : expWeight a lam (a + ((j + 1 : ℕ) : ℝ)) = (1 - lam) ^ (j + 1) := by
      simpa only [Int.cast_natCast, zpow_natCast] using
        expWeight_add_intCast a lam ((j + 1 : ℕ) : ℤ)
    have hrp : Real.risingPow (a + ((j + 1 : ℕ) : ℝ) - a) ((i : ℝ) - α) /
        Real.Gamma ((i : ℝ) - α + 1) =
        (-1 : ℝ) ^ j * Ring.choose (-((i : ℝ) - α + 1)) j := by
      rw [neg_one_pow_mul_choose_eq_multichoose, neg_neg,
        ← Real.risingPow_natCast_sub_one_div_Gamma hgam_i j]
      congr 2 <;> push_cast <;> ring
    have hch : Ring.choose ((-((i : ℝ) - α + 1) : ℝ) : ℂ) j =
        ((Ring.choose (-((i : ℝ) - α + 1)) j : ℝ) : ℂ) :=
      (Ring.map_choose Complex.ofRealHom (-((i : ℝ) - α + 1)) j).symm
    have hlhs :
        (|1 - lam|⁻¹ * |expNablaDiff a i lam x a|) *
          ‖((-1 : ℂ) ^ j * Ring.choose ((-((i : ℝ) - α + 1) : ℝ) : ℂ) j) *
            (1 - ((1 - q : ℝ) : ℂ)) ^ j‖ =
          (|1 - lam|⁻¹ * |expNablaDiff a i lam x a|) *
            (|Ring.choose (-((i : ℝ) - α + 1)) j| * q ^ j) := by
      rw [hch, show (1 : ℂ) - ((1 - q : ℝ) : ℂ) = (q : ℂ) by push_cast; ring,
        norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
        Complex.norm_real, Real.norm_eq_abs, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg hq0]
    have hrhs :
        ‖F i j‖ =
          (|1 - lam|⁻¹ * |expNablaDiff a i lam x a|) *
            (|Ring.choose (-((i : ℝ) - α + 1)) j| * q ^ j) := by
      dsimp only [F]
      rw [hrp, hw, norm_mul, norm_pow, norm_sub_rev, Complex.norm_real, Real.norm_eq_abs,
        abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_inv, abs_pow, pow_succ, mul_inv]
      dsimp only [q]
      rw [div_pow]
      field_simp [pow_ne_zero j h1lam_pos.ne']
    rw [hlhs, hrhs]
  let N : ℕ := Nat.ceil α
  have htail_eq : ∀ m : ℕ,
      (∑' j : ℕ, ‖F (m + N) j‖) =
        (|1 - lam|⁻¹ * (1 - q) ^ (α - 1 - (N : ℝ))) *
          (|expNablaDiff a (m + N) lam x a| / (1 - q) ^ m) := by
    intro m
    have hβ : 0 ≤ ((m + N : ℕ) : ℝ) - α := by
      have hN : α ≤ (N : ℝ) := Nat.le_ceil α
      have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      push_cast; linarith
    have hrow := (hasSum_risingPow_mul_pow_of_nonneg hβ hq0 hq1).mul_left
      (|1 - lam|⁻¹ * |expNablaDiff a (m + N) lam x a|)
    have heq_j : ∀ j : ℕ, ‖F (m + N) j‖ =
        (|1 - lam|⁻¹ * |expNablaDiff a (m + N) lam x a|) *
          (Real.risingPow ((j : ℝ) + 1) (((m + N : ℕ) : ℝ) - α) /
            Real.Gamma (((m + N : ℕ) : ℝ) - α + 1) * q ^ j) := by
      intro j
      have hw : expWeight a lam (a + ((j + 1 : ℕ) : ℝ)) = (1 - lam) ^ (j + 1) := by
        simpa only [Int.cast_natCast, zpow_natCast] using
          expWeight_add_intCast a lam ((j + 1 : ℕ) : ℤ)
      have hrp_nonneg : 0 ≤ Real.risingPow ((j : ℝ) + 1) (((m + N : ℕ) : ℝ) - α) /
          Real.Gamma (((m + N : ℕ) : ℝ) - α + 1) := by
        rw [Real.risingPow_def]
        exact div_nonneg (div_nonneg (Real.Gamma_pos_of_pos
            (by linarith [Nat.cast_nonneg (α := ℝ) j])).le
          (Real.Gamma_pos_of_pos (by positivity)).le) (Real.Gamma_pos_of_pos (by linarith)).le
      dsimp only [F]
      rw [norm_mul, norm_pow, norm_sub_rev, Complex.norm_real, Real.norm_eq_abs,
        show a + ((j + 1 : ℕ) : ℝ) - a = (j : ℝ) + 1 by push_cast; ring, hw,
        abs_mul, abs_mul, abs_of_nonneg hrp_nonneg, abs_inv, abs_pow, pow_succ, mul_inv]
      dsimp only [q]
      rw [div_pow]
      field_simp [pow_ne_zero j h1lam_pos.ne']
    rw [(hrow.congr_fun fun j ↦ heq_j j).tsum_eq]
    have hexp : -(((m + N : ℕ) : ℝ) - α + 1) = (α - 1 - (N : ℝ)) + -(m : ℝ) := by
      push_cast; ring
    rw [hexp, Real.rpow_add h1q_pos, Real.rpow_neg h1q_pos.le, Real.rpow_natCast]
    ring
  have houter : Summable fun i : ℕ ↦ ∑' j : ℕ, ‖F i j‖ := by
    rw [← summable_nat_add_iff N]
    have hshift_sum : Summable fun m : ℕ ↦ |expNablaDiff a (m + N) lam x a| / (1 - q) ^ m := by
      have hsum_q : Summable fun i : ℕ ↦ |expNablaDiff a i lam x a| / (1 - q) ^ i := hsum
      have h1 := ((summable_nat_add_iff N).mpr hsum_q).mul_left ((1 - q) ^ N)
      refine h1.congr fun m ↦ ?_
      rw [pow_add]
      field_simp [pow_ne_zero N h1q_pos.ne', pow_ne_zero m h1q_pos.ne']
    exact (hshift_sum.mul_left (|1 - lam|⁻¹ * (1 - q) ^ (α - 1 - (N : ℝ)))).congr fun m ↦
      (htail_eq m).symm
  have hA : ∀ i : ℕ, HasSum (fun j : ℕ ↦ F i j)
      ((1 / (1 - (lam : ℂ))) *
        (1 / (u ^ (((i : ℝ) - α + 1 : ℝ) : ℂ))) *
        (expNablaDiff a i lam x a : ℂ)) := by
    intro i
    let g : ℝ → ℝ := fun k ↦
      Real.risingPow (k - a) ((i : ℝ) - α) / Real.Gamma ((i : ℝ) - α + 1) * (expWeight a lam k)⁻¹
    obtain ⟨hsum_i, heq_i⟩ := nablaLaplace_risingPow_div_Gamma_inv_expWeight
      (a := a) (β := (i : ℝ) - α) (gamma_sub_add_one_ne_zero_of_notMem_posInts hα i) hlam hs
    have hi : HasSum (fun j : ℕ ↦
        (1 - s) ^ j * ((g (a + ((j + 1 : ℕ) : ℝ)) : ℝ) : ℂ) * (expNablaDiff a i lam x a : ℂ))
        (nablaLaplace a g s * (expNablaDiff a i lam x a : ℂ)) := by
      rw [nablaLaplace_def]
      exact ((nablaLaplaceSummable_iff a g s).mp hsum_i).hasSum.mul_right _
    rw [heq_i] at hi
    exact hi.congr_fun fun j ↦ by dsimp only [F, g]; push_cast; ring
  have hB : ∀ j : ℕ, HasSum (fun i : ℕ ↦ F i j)
      ((1 - s) ^ j * ((expGrunwaldNabla a α lam x (a + ((j + 1 : ℕ) : ℝ)) : ℝ) : ℂ)) := by
    intro j
    have hk_j : a + ((j + 1 : ℕ) : ℝ) ∈ discreteRay (a + 1) := ⟨j, by push_cast; ring⟩
    have hwa : expWeight a lam a ≠ 0 := by rw [expWeight_self]; exact one_ne_zero
    have htay := hasSum_temperedGrunwaldNabla hα hz hwa hk_j
    rw [← expGrunwaldNabla_def] at htay
    have hc := (Complex.hasSum_ofReal.mpr htay).mul_left ((1 - s) ^ j)
    refine hc.congr_fun fun i ↦ ?_
    dsimp only [F]
    rw [expNablaDiff_def, expWeight_self, one_div]
  obtain ⟨hB_sum, hA_sum⟩ := hasSum_swap_of_summable_norm hnorm_row houter hA hB
  rw [← nablaLaplace_def] at hA_sum
  obtain ⟨_, hx_hasSum⟩ := hasSum_nablaLaplace_analytic hz hlam hs hsum
  have hmul_α := hx_hasSum.mul_left (u ^ (α : ℂ))
  have hmul_congr : HasSum (fun i : ℕ ↦
      (1 / (1 - (lam : ℂ))) * (1 / (u ^ (((i : ℝ) - α + 1 : ℝ) : ℂ))) *
        (expNablaDiff a i lam x a : ℂ))
      (u ^ (α : ℂ) * nablaLaplace a x s) := by
    refine hmul_α.congr_fun fun i ↦ ?_
    have hcpow : u ^ (α : ℂ) * (1 / (u ^ (i + 1))) =
        1 / (u ^ (((i : ℝ) - α + 1 : ℝ) : ℂ)) := by
      rw [← Complex.cpow_natCast, one_div, ← Complex.cpow_neg, ← Complex.cpow_add _ _ hu_ne,
        one_div, ← Complex.cpow_neg]
      congr 1; push_cast; ring
    linear_combination (1 / (1 - (lam : ℂ))) * (expNablaDiff a i lam x a : ℂ) * hcpow.symm
  exact ⟨(nablaLaplaceSummable_iff _ _ _).mpr hB_sum, hA_sum, hA_sum.unique hmul_congr⟩

/-- Analytic confirmation of the `expRLNabla` nabla Laplace transform on `α ∈ (n - 1, n)`
(`1 ≤ n`). -/
theorem nablaLaplace_expRLNabla_analytic {n : ℕ} (hn : 1 ≤ n) {a α lam : ℝ}
    (hα : α ∈ Set.Ioo ((n : ℝ) - 1) (n : ℝ)) {x : ℝ → ℝ}
    (hz : HasNablaTaylorSeriesAt a (fun k ↦ expWeight a lam k * x k))
    (hlam : lam ≠ 1) {s : ℂ} (hs : ‖s - 1‖ < |1 - lam|)
    (hsum : Summable fun i : ℕ ↦
      |expNablaDiff a i lam x a| / (1 - ‖s - 1‖ / |1 - lam|) ^ i) :
    nablaLaplaceSummable a (expRLNabla a α lam x) s ∧
      HasSum (fun i : ℕ ↦
        (1 / (1 - (lam : ℂ))) *
          (1 / (((s - (lam : ℂ)) / (1 - (lam : ℂ))) ^ (((i : ℝ) - α + 1 : ℝ) : ℂ))) *
          (expNablaDiff a i lam x a : ℂ))
        (nablaLaplace a (expRLNabla a α lam x) s) ∧
      nablaLaplace a (expRLNabla a α lam x) s =
        (((s - (lam : ℂ)) / (1 - (lam : ℂ))) ^ (α : ℂ)) * nablaLaplace a x s := by
  have hcongr : ∀ k ∈ discreteRay (a + 1),
      expRLNabla a α lam x k = expGrunwaldNabla a α lam x k := by
    intro k hk
    rw [expRLNabla_def, expGrunwaldNabla_def]
    exact temperedRLNabla_eq_temperedGrunwaldNabla hn hα hk (expWeight a lam) x
  obtain ⟨hg_sum, hg_hasSum, hg_eq⟩ :=
    nablaLaplace_expGrunwaldNabla_analytic (notMem_posInts_of_mem_Ioo hα) hz hlam hs hsum
  refine ⟨(nablaLaplaceSummable_congr hcongr s).mpr hg_sum, ?_, ?_⟩
  · rwa [nablaLaplace_congr hcongr s]
  · rwa [nablaLaplace_congr hcongr s]

/-- Analytic confirmation of the `expCaputoNabla` nabla Laplace transform on `α ∈ (n - 1, n)`
(`1 ≤ n`): shifted series identity over `m ↦ m + n` and closed form with prefactor
`1 / (1 - lam)`. -/
theorem nablaLaplace_expCaputoNabla_analytic {n : ℕ} (hn : 1 ≤ n) {a α lam : ℝ}
    (hα : α ∈ Set.Ioo ((n : ℝ) - 1) (n : ℝ)) {x : ℝ → ℝ}
    (hz : HasNablaTaylorSeriesAt a (fun k ↦ expWeight a lam k * x k))
    (hlam : lam ≠ 1) {s : ℂ} (hs : ‖s - 1‖ < |1 - lam|)
    (hsum : Summable fun i : ℕ ↦
      |expNablaDiff a i lam x a| / (1 - ‖s - 1‖ / |1 - lam|) ^ i) :
    nablaLaplaceSummable a (expCaputoNabla a α lam x) s ∧
      HasSum (fun m : ℕ ↦
        (1 / (1 - (lam : ℂ))) *
          (1 / (((s - (lam : ℂ)) / (1 - (lam : ℂ))) ^
            ((((m + n : ℕ) : ℝ) - α + 1 : ℝ) : ℂ))) *
          (expNablaDiff a (m + n) lam x a : ℂ))
        (nablaLaplace a (expCaputoNabla a α lam x) s) ∧
      nablaLaplace a (expCaputoNabla a α lam x) s =
        (((s - (lam : ℂ)) / (1 - (lam : ℂ))) ^ (α : ℂ)) * nablaLaplace a x s -
          (1 / (1 - (lam : ℂ))) *
            ∑ i ∈ Finset.range n,
              (((s - (lam : ℂ)) / (1 - (lam : ℂ))) ^ ((α - (i : ℝ) - 1 : ℝ) : ℂ)) *
                (expNablaDiff a i lam x a : ℂ) := by
  have hnotPos := notMem_posInts_of_mem_Ioo hα
  obtain ⟨hg_sum, hg_hasSum, hg_eq⟩ :=
    nablaLaplace_expGrunwaldNabla_analytic hnotPos hz hlam hs hsum
  let g : ℕ → ℝ → ℝ := fun i k ↦
    Real.risingPow (k - a) ((i : ℝ) - α) / Real.Gamma ((i : ℝ) - α + 1) *
      (expWeight a lam k)⁻¹ * expNablaDiff a i lam x a
  have hg_i : ∀ i : ℕ, nablaLaplaceSummable a (g i) s ∧
      nablaLaplace a (g i) s =
        (1 / (1 - (lam : ℂ))) *
          (1 / (((s - (lam : ℂ)) / (1 - (lam : ℂ))) ^ (((i : ℝ) - α + 1 : ℝ) : ℂ))) *
          (expNablaDiff a i lam x a : ℂ) := by
    intro i
    obtain ⟨hs_i, he_i⟩ := nablaLaplace_risingPow_div_Gamma_inv_expWeight (a := a)
      (β := (i : ℝ) - α) (gamma_sub_add_one_ne_zero_of_notMem_posInts hnotPos i) hlam hs
    have hmul : g i = fun k ↦ expNablaDiff a i lam x a *
        (Real.risingPow (k - a) ((i : ℝ) - α) / Real.Gamma ((i : ℝ) - α + 1) *
          (expWeight a lam k)⁻¹) := by ext k; dsimp [g]; ring
    rw [hmul]
    refine ⟨nablaLaplaceSummable_const_mul _ hs_i, ?_⟩
    rw [nablaLaplace_const_mul, he_i]; ring
  have hfin_sum : nablaLaplaceSummable a (fun k ↦ ∑ i ∈ Finset.range n, g i k) s :=
    nablaLaplaceSummable_finset_sum (Finset.range n) fun i _ ↦ (hg_i i).1
  have hcongr_cap : ∀ k ∈ discreteRay (a + 1),
      expCaputoNabla a α lam x k =
        expGrunwaldNabla a α lam x k - ∑ i ∈ Finset.range n, g i k := by
    intro k hk
    have hwa : expWeight a lam a ≠ 0 := by rw [expWeight_self]; exact one_ne_zero
    have hrel := temperedRLNabla_eq_temperedCaputoNabla_add hn hα hwa hk x
    rw [temperedRLNabla_eq_temperedGrunwaldNabla hn hα hk, ← expGrunwaldNabla_def,
      ← expCaputoNabla_def, expWeight_self] at hrel
    have hsum_eq :
        (∑ i ∈ Finset.range n,
          Real.risingPow (k - a) ((i : ℝ) - α) / Real.Gamma ((i : ℝ) - α + 1) *
            (1 / expWeight a lam k) * temperedNablaDiff i (expWeight a lam) x a) =
          ∑ i ∈ Finset.range n, g i k :=
      Finset.sum_congr rfl fun i _ ↦ by dsimp [g]; rw [one_div, expNablaDiff_def]
    linarith
  have hcap_sum : nablaLaplaceSummable a (expCaputoNabla a α lam x) s :=
    (nablaLaplaceSummable_congr hcongr_cap s).mpr (nablaLaplaceSummable_sub hg_sum hfin_sum)
  have hcap_lap :
      nablaLaplace a (expCaputoNabla a α lam x) s =
        nablaLaplace a (expGrunwaldNabla a α lam x) s -
          ∑ i ∈ Finset.range n,
            (1 / (1 - (lam : ℂ))) *
              (1 / (((s - (lam : ℂ)) / (1 - (lam : ℂ))) ^ (((i : ℝ) - α + 1 : ℝ) : ℂ))) *
              (expNablaDiff a i lam x a : ℂ) := by
    rw [nablaLaplace_congr hcongr_cap s, nablaLaplace_sub hg_sum hfin_sum,
      nablaLaplace_finset_sum (Finset.range n) fun i _ ↦ (hg_i i).1]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ (hg_i i).2
  have hshift := (hasSum_nat_add_iff' n).mpr hg_hasSum
  rw [← hcap_lap] at hshift
  refine ⟨hcap_sum, hshift, ?_⟩
  rw [hcap_lap, hg_eq, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hcpow :
      1 / (((s - (lam : ℂ)) / (1 - (lam : ℂ))) ^ (((i : ℝ) - α + 1 : ℝ) : ℂ)) =
        (((s - (lam : ℂ)) / (1 - (lam : ℂ))) ^ ((α - (i : ℝ) - 1 : ℝ) : ℂ)) := by
    rw [one_div, ← Complex.cpow_neg]
    congr 1; push_cast; ring
  rw [hcpow, mul_assoc]

/-! ### Counterexamples and intended-domain joint non-vacuity witness -/

private lemma nablaLaplace_at_one (a : ℝ) (f : ℝ → ℝ) :
    nablaLaplaceSummable a f 1 ∧ nablaLaplace a f 1 = ((f (a + 1) : ℝ) : ℂ) := by
  have hfun : (fun j : ℕ ↦ (1 - (1 : ℂ)) ^ j * ((f (a + ((j + 1 : ℕ) : ℝ)) : ℝ) : ℂ)) =
      fun j : ℕ ↦ if j = 0 then ((f (a + 1) : ℝ) : ℂ) else 0 := by
    ext j
    cases j with
    | zero => simp
    | succ j => simp [pow_succ]
  have hsum : HasSum (fun j : ℕ ↦ (1 - (1 : ℂ)) ^ j * ((f (a + ((j + 1 : ℕ) : ℝ)) : ℝ) : ℂ))
      ((f (a + 1) : ℝ) : ℂ) := by
    rw [hfun]; exact hasSum_ite_eq 0 _
  exact ⟨(nablaLaplaceSummable_iff _ _ _).mpr hsum.summable, by
    rw [nablaLaplace_def]; exact hsum.tsum_eq⟩

private lemma backwardDiff_iter_three_quarters_pow (i : ℕ) :
    (backwardDiff (1 : ℝ))^[i] (fun t : ℝ ↦ (3 / 4 : ℝ) ^ t) =
      fun t : ℝ ↦ (-1 / 3 : ℝ) ^ i * (3 / 4 : ℝ) ^ t := by
  induction i with
  | zero => ext t; simp
  | succ i ih =>
    ext t
    rw [Function.iterate_succ_apply', backwardDiff_apply, congrFun ih t, congrFun ih (t - 1),
      show t - 1 = t + (-1 : ℝ) by ring,
      Real.rpow_add (by norm_num : (0 : ℝ) < 3 / 4), Real.rpow_neg_one, pow_succ]
    norm_num
    ring

private lemma hasNablaTaylorSeriesAt_three_quarters_pow :
    HasNablaTaylorSeriesAt 0 (fun t : ℝ ↦ (3 / 4 : ℝ) ^ t) := by
  rw [hasNablaTaylorSeriesAt_iff]
  intro k hk
  rcases (mem_discreteRay_iff 0 k).mp hk with ⟨m, rfl⟩
  have hd : ∀ i : ℕ,
      (backwardDiff (1 : ℝ))^[i] (fun t : ℝ ↦ (3 / 4 : ℝ) ^ t) 0 = (-1 / 3 : ℝ) ^ i :=
    fun i ↦ by rw [congrFun (backwardDiff_iter_three_quarters_pow i) 0, Real.rpow_zero, mul_one]
  cases m with
  | zero =>
    have h0 : (fun i : ℕ ↦
        (ascPochhammer ℝ i).eval ((0 : ℝ) + ((0 : ℕ) : ℝ) - 0) / (i.factorial : ℝ) *
          (backwardDiff (1 : ℝ))^[i] (fun t : ℝ ↦ (3 / 4 : ℝ) ^ t) 0) =
        fun i : ℕ ↦ if i = 0 then (1 : ℝ) else 0 := by
      ext i
      cases i with
      | zero => rw [hd 0]; simp
      | succ s => simp [ascPochhammer_succ_left]
    rw [h0]
    simpa using hasSum_ite_eq (0 : ℕ) (1 : ℝ)
  | succ r =>
    have hu : ‖1 - ((4 / 3 : ℝ) : ℂ)‖ < 1 := by
      rw [show (1 : ℂ) - ((4 / 3 : ℝ) : ℂ) = ((-1 / 3 : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real]
      norm_num
    let β : ℝ := -((r + 1 : ℕ) : ℝ)
    obtain ⟨_, hbin⟩ := hasSum_binomial_one_sub β (u := ((4 / 3 : ℝ) : ℂ)) hu
    have hre := Complex.hasSum_re hbin
    have hrhs : (((4 / 3 : ℝ) : ℂ) ^ (β : ℂ)).re =
        (3 / 4 : ℝ) ^ (0 + ((r + 1 : ℕ) : ℝ)) := by
      rw [← Complex.ofReal_cpow (by norm_num : (0 : ℝ) ≤ 4 / 3), Complex.ofReal_re]
      dsimp only [β]
      rw [zero_add, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4 / 3), Real.rpow_natCast,
        Real.rpow_natCast, ← inv_pow]
      norm_num
    rw [hrhs] at hre
    refine hre.congr_fun fun i ↦ ?_
    have hm := Ring.factorial_nsmul_multichoose_eq_ascPochhammer ((r + 1 : ℕ) : ℝ) i
    rw [nsmul_eq_mul, Polynomial.ascPochhammer_smeval_eq_eval] at hm
    have hfac : (i.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
    have hcoeff : (ascPochhammer ℝ i).eval (0 + ((r + 1 : ℕ) : ℝ) - 0) / (i.factorial : ℝ) =
        (-1 : ℝ) ^ i * Ring.choose (-((r + 1 : ℕ) : ℝ)) i := by
      rw [zero_add, sub_zero, ← hm, mul_div_cancel_left₀ _ hfac,
        neg_one_pow_mul_choose_eq_multichoose, neg_neg]
    have hch : Ring.choose (β : ℂ) i = ((Ring.choose β i : ℝ) : ℂ) :=
      (Ring.map_choose Complex.ofRealHom β i).symm
    rw [hd i, hcoeff, hch, show (1 : ℂ) - ((4 / 3 : ℝ) : ℂ) = ((-1 / 3 : ℝ) : ℂ) by
      push_cast; ring]
    dsimp only [β]
    have hcast :
        ((-1 : ℂ) ^ i * ((Ring.choose (-((r + 1 : ℕ) : ℝ)) i : ℝ) : ℂ)) *
          ((-1 / 3 : ℝ) : ℂ) ^ i =
        ((((-1 : ℝ) ^ i * Ring.choose (-((r + 1 : ℕ) : ℝ)) i *
          (-1 / 3 : ℝ) ^ i : ℝ)) : ℂ) := by
      push_cast; ring
    rw [hcast, Complex.ofReal_re]

/-- Counterexample (`a = 0`, `lam = 1 / 4`, `s = 1`, `n = 1`, `x(t) = 1`) satisfying both
unweighted and weighted `HasNablaTaylorSeriesAt`, disk Laplace convergence, and series-interchange
summability, showing that omitting the factor `1 / (1 - lam)` in the analytic confirmation of
`nablaLaplace a (expNablaDiff a n lam x)` fails under both `expNablaDiff` and untempered
`backwardDiff` initial values (`-1 / 3 ≠ 0`). -/
theorem errata_eq3_100_missing_inv_one_sub_lam_counterexample :
    let x : ℝ → ℝ := fun _ ↦ (1 : ℝ)
    (1 / 4 : ℝ) ≠ 1 ∧ ‖(1 : ℂ) - 1‖ < |1 - (1 / 4 : ℝ)| ∧
      (∀ z : ℂ, ‖z - 1‖ < 1 → nablaLaplaceSummable 0 x z) ∧
      HasNablaTaylorSeriesAt 0 x ∧
      HasNablaTaylorSeriesAt 0 (fun k ↦ expWeight 0 (1 / 4) k * x k) ∧
      Summable (fun i : ℕ ↦
        |expNablaDiff 0 i (1 / 4) x 0| / (1 - ‖(1 : ℂ) - 1‖ / |1 - (1 / 4 : ℝ)|) ^ i) ∧
      nablaLaplace 0 (expNablaDiff 0 1 (1 / 4) x) 1 ≠
        (((1 - ((1 / 4 : ℝ) : ℂ)) / (1 - ((1 / 4 : ℝ) : ℂ))) ^ (1 : ℕ)) * nablaLaplace 0 x 1 -
          ∑ i ∈ Finset.range 1,
            ((1 - ((1 / 4 : ℝ) : ℂ)) / (1 - ((1 / 4 : ℝ) : ℂ))) ^ (1 - i - 1) *
              (expNablaDiff 0 i (1 / 4) x 0 : ℂ) ∧
      nablaLaplace 0 (expNablaDiff 0 1 (1 / 4) x) 1 ≠
        (((1 - ((1 / 4 : ℝ) : ℂ)) / (1 - ((1 / 4 : ℝ) : ℂ))) ^ (1 : ℕ)) * nablaLaplace 0 x 1 -
          ∑ i ∈ Finset.range 1,
            ((1 - ((1 / 4 : ℝ) : ℂ)) / (1 - ((1 / 4 : ℝ) : ℂ))) ^ (1 - i - 1) *
              ((((backwardDiff (1 : ℝ))^[i] x 0) : ℝ) : ℂ) := by
  intro x
  have hwx : (fun k : ℝ ↦ expWeight 0 (1 / 4) k * x k) = fun k : ℝ ↦ (3 / 4 : ℝ) ^ k := by
    ext k
    dsimp only [x]
    rw [expWeight_def, sub_zero, mul_one]
    norm_num
  have hx_tay : HasNablaTaylorSeriesAt 0 x := by
    rw [hasNablaTaylorSeriesAt_iff]
    intro k _
    have h0 : (fun i : ℕ ↦ (ascPochhammer ℝ i).eval (k - 0) / (i.factorial : ℝ) *
        (backwardDiff (1 : ℝ))^[i] x 0) =
        fun i : ℕ ↦ if i = 0 then (1 : ℝ) else 0 := by
      ext i
      cases i with
      | zero => simp [x]
      | succ m => simp [x, backwardDiff_iter_succ_const]
    rw [h0]
    exact hasSum_ite_eq 0 1
  have hz : HasNablaTaylorSeriesAt 0 (fun k ↦ expWeight 0 (1 / 4) k * x k) := by
    rw [hwx]
    exact hasNablaTaylorSeriesAt_three_quarters_pow
  have hconv : ∀ z : ℂ, ‖z - 1‖ < 1 → nablaLaplaceSummable 0 x z := by
    intro z hz'
    rw [nablaLaplaceSummable_iff]
    have hlt : ‖(1 : ℂ) - z‖ < 1 := by rwa [norm_sub_rev]
    refine (summable_geometric_iff_norm_lt_one.mpr hlt).congr fun j ↦ ?_
    simp [x]
  have hd : ∀ i : ℕ, expNablaDiff 0 i (1 / 4) x 0 = (-1 / 3 : ℝ) ^ i := by
    intro i
    rw [expNablaDiff_def, temperedNablaDiff_def, hwx, expWeight_self, inv_one, one_mul,
      congrFun (backwardDiff_iter_three_quarters_pow i) 0, Real.rpow_zero, mul_one]
  have hsum : Summable (fun i : ℕ ↦
      |expNablaDiff 0 i (1 / 4) x 0| / (1 - ‖(1 : ℂ) - 1‖ / |1 - (1 / 4 : ℝ)|) ^ i) := by
    refine (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 3)
      (by norm_num : (1 / 3 : ℝ) < 1)).congr fun i ↦ ?_
    rw [hd i, sub_self, norm_zero, zero_div, sub_zero, one_pow, div_one, abs_pow]
    norm_num
  have hlhs : nablaLaplace 0 (expNablaDiff 0 1 (1 / 4) x) 1 = ((-1 / 3 : ℝ) : ℂ) := by
    rw [(nablaLaplace_at_one 0 _).2, zero_add, expNablaDiff_def, temperedNablaDiff_def, hwx,
      congrFun (backwardDiff_iter_three_quarters_pow 1) 1, expWeight_def, sub_zero,
      Real.rpow_one, Real.rpow_one]
    norm_num
  have hx1 : nablaLaplace 0 x 1 = 1 := by
    rw [(nablaLaplace_at_one 0 x).2]
    simp [x]
  have hratio : (1 - ((1 / 4 : ℝ) : ℂ)) / (1 - ((1 / 4 : ℝ) : ℂ)) = 1 := by norm_num
  refine ⟨by norm_num, by norm_num, hconv, hx_tay, hz, hsum, ?_, ?_⟩
  · rw [hlhs, hx1, Finset.sum_range_one, hd 0, hratio]
    norm_num
  · rw [hlhs, hx1, Finset.sum_range_one, Function.iterate_zero_apply, hratio]
    dsimp [x]
    norm_num

/-- Counterexample (`a = 0`, `lam = 1 / 4`, `s = 1`, `n = 1`, `α = 1 / 2`, `x(t) = 1`) satisfying
both unweighted and weighted `HasNablaTaylorSeriesAt`, disk Laplace convergence, and
series-interchange summability, showing that omitting the factor `1 / (1 - lam)` in the analytic
confirmation of `nablaLaplace a (expCaputoNabla a α lam x)` fails (`-1 / 3 ≠ 0`). -/
theorem errata_eq3_102_missing_inv_one_sub_lam_counterexample :
    let x : ℝ → ℝ := fun _ ↦ (1 : ℝ)
    1 ≤ (1 : ℕ) ∧ (1 / 2 : ℝ) ∈ Set.Ioo (((1 : ℕ) : ℝ) - 1) ((1 : ℕ) : ℝ) ∧
      (1 / 4 : ℝ) ≠ 1 ∧ ‖(1 : ℂ) - 1‖ < |1 - (1 / 4 : ℝ)| ∧
      (∀ z : ℂ, ‖z - 1‖ < 1 → nablaLaplaceSummable 0 x z) ∧
      HasNablaTaylorSeriesAt 0 x ∧
      HasNablaTaylorSeriesAt 0 (fun k ↦ expWeight 0 (1 / 4) k * x k) ∧
      Summable (fun i : ℕ ↦
        |expNablaDiff 0 i (1 / 4) x 0| / (1 - ‖(1 : ℂ) - 1‖ / |1 - (1 / 4 : ℝ)|) ^ i) ∧
      nablaLaplace 0 (expCaputoNabla 0 (1 / 2) (1 / 4) x) 1 ≠
        (((1 - ((1 / 4 : ℝ) : ℂ)) / (1 - ((1 / 4 : ℝ) : ℂ))) ^ ((1 / 2 : ℝ) : ℂ)) *
            nablaLaplace 0 x 1 -
          ∑ i ∈ Finset.range 1,
            (((1 - ((1 / 4 : ℝ) : ℂ)) / (1 - ((1 / 4 : ℝ) : ℂ))) ^
              (((1 / 2 : ℝ) - (i : ℝ) - 1 : ℝ) : ℂ)) *
              (expNablaDiff 0 i (1 / 4) x 0 : ℂ) := by
  intro x
  obtain ⟨hlam, hs, hconv, hx_tay, hz, hsum, _, _⟩ :=
    errata_eq3_100_missing_inv_one_sub_lam_counterexample
  have hIoo : (1 / 2 : ℝ) ∈ Set.Ioo (((1 : ℕ) : ℝ) - 1) ((1 : ℕ) : ℝ) := by
    rw [Set.mem_Ioo]; norm_num
  have hwx : (fun k : ℝ ↦ expWeight 0 (1 / 4) k * x k) = fun k : ℝ ↦ (3 / 4 : ℝ) ^ k := by
    ext k
    dsimp only [x]
    rw [expWeight_def, sub_zero, mul_one]
    norm_num
  have hd_zero : expNablaDiff 0 0 (1 / 4) x 0 = 1 := by
    rw [expNablaDiff_def, temperedNablaDiff_def, hwx]; simp
  have hlhs : nablaLaplace 0 (expCaputoNabla 0 (1 / 2) (1 / 4) x) 1 = ((-1 / 3 : ℝ) : ℂ) := by
    rw [(nablaLaplace_at_one 0 _).2, zero_add, expCaputoNabla_def, temperedCaputoNabla_def, hwx,
      nablaCaputoDiff_def]
    dsimp only
    rw [natFloor_add_one_of_mem_Ioo (le_refl 1) hIoo, nablaFracSum_def,
      show (0 : ℝ) + 1 = 1 by norm_num, raySum_self,
      congrFun (backwardDiff_iter_three_quarters_pow 1) 1, expWeight_def, sub_zero,
      Real.rpow_one, Real.rpow_one]
    have hg : Real.Gamma (1 / 2 : ℝ) ≠ 0 :=
      ne_of_gt (Real.Gamma_pos_of_pos (by norm_num))
    have hris : Real.risingPow (1 - (1 - 1) : ℝ) (((1 : ℕ) : ℝ) - 1 / 2 - 1) =
        Real.Gamma (1 / 2 : ℝ) := by
      rw [show (1 : ℝ) - (1 - 1) = 1 by norm_num,
        show ((1 : ℕ) : ℝ) - 1 / 2 - 1 = 1 / 2 - 1 by norm_num,
        Real.risingPow_def, show (1 : ℝ) + (1 / 2 - 1) = 1 / 2 by norm_num,
        Real.Gamma_one, div_one]
    rw [hris, show ((1 : ℕ) : ℝ) - 1 / 2 = 1 / 2 by norm_num, inv_mul_cancel_left₀ hg]
    norm_num
  have hx1 : nablaLaplace 0 x 1 = 1 := by
    rw [(nablaLaplace_at_one 0 x).2]
    simp [x]
  have hratio : (1 - ((1 / 4 : ℝ) : ℂ)) / (1 - ((1 / 4 : ℝ) : ℂ)) = 1 := by norm_num
  refine ⟨le_refl 1, hIoo, hlam, hs, hconv, hx_tay, hz, hsum, ?_⟩
  rw [hlhs, hx1, Finset.sum_range_one, hd_zero, hratio, Complex.one_cpow, Complex.one_cpow]
  norm_num

private lemma not_summable_of_one_le_norm {f : ℕ → ℂ} (h : ∀ m : ℕ, 1 ≤ ‖f m‖) :
    ¬ Summable f := by
  intro hsum
  have ht := hsum.tendsto_atTop_zero.norm
  rw [norm_zero] at ht
  have hev := ht.eventually (gt_mem_nhds zero_lt_one)
  rcases hev.exists with ⟨m, hm⟩
  linarith [h m, hm]

/-- Counterexample (`a = 0`, `lam = 0`, `x(t) = (3 / 4)^t`, `r = 4 / 3`, `s = 1 / 4`, `n = 1`,
`α = 1 / 2`) showing that Taylor analyticity (`HasNablaTaylorSeriesAt`) of both `x` and
`expWeight a lam * x` together with disk Laplace convergence on `‖z - 1‖ < r` and
`‖s - 1‖ < min r |1 - lam|` do not suffice for the term-by-term inverse-frequency series in the
analytic confirmations of `expNablaDiff`, `expGrunwaldNabla`, and `expCaputoNabla` to converge. -/
theorem errata_eq3_100_analytic_interchange_counterexample :
    let x : ℝ → ℝ := fun t ↦ (3 / 4 : ℝ) ^ t
    let s : ℂ := ((1 / 4 : ℝ) : ℂ)
    HasNablaTaylorSeriesAt 0 x ∧
      HasNablaTaylorSeriesAt 0 (fun k ↦ expWeight 0 0 k * x k) ∧
      (0 : ℝ) < 4 / 3 ∧ (0 : ℝ) ≠ 1 ∧ 1 ≤ (1 : ℕ) ∧
      (1 / 2 : ℝ) ∈ Set.Ioo (((1 : ℕ) : ℝ) - 1) ((1 : ℕ) : ℝ) ∧
      (1 / 2 : ℝ) ∉ posInts ∧
      (∀ z : ℂ, ‖z - 1‖ < 4 / 3 → nablaLaplaceSummable 0 x z) ∧
      ‖s - 1‖ < min (4 / 3) |1 - (0 : ℝ)| ∧
      ¬ Summable (fun m : ℕ ↦
        (1 / (1 - ((0 : ℝ) : ℂ))) *
          (1 / (((s - ((0 : ℝ) : ℂ)) / (1 - ((0 : ℝ) : ℂ))) ^ (m + 1))) *
          (expNablaDiff 0 (m + 1) 0 x 0 : ℂ)) ∧
      ¬ Summable (fun i : ℕ ↦
        (1 / (1 - ((0 : ℝ) : ℂ))) *
          (1 / (((s - ((0 : ℝ) : ℂ)) / (1 - ((0 : ℝ) : ℂ))) ^
            (((i : ℝ) - 1 / 2 + 1 : ℝ) : ℂ))) *
          (expNablaDiff 0 i 0 x 0 : ℂ)) ∧
      ¬ Summable (fun m : ℕ ↦
        (1 / (1 - ((0 : ℝ) : ℂ))) *
          (1 / (((s - ((0 : ℝ) : ℂ)) / (1 - ((0 : ℝ) : ℂ))) ^
            ((((m + 1 : ℕ) : ℝ) - 1 / 2 + 1 : ℝ) : ℂ))) *
          (expNablaDiff 0 (m + 1) 0 x 0 : ℂ)) := by
  intro x s
  have hwx : (fun k : ℝ ↦ expWeight 0 0 k * x k) = x := by
    ext k; simp [expWeight_def]
  have hx_tay : HasNablaTaylorSeriesAt 0 x := hasNablaTaylorSeriesAt_three_quarters_pow
  have hIoo : (1 / 2 : ℝ) ∈ Set.Ioo (((1 : ℕ) : ℝ) - 1) ((1 : ℕ) : ℝ) := by
    rw [Set.mem_Ioo]; norm_num
  have hd : ∀ i : ℕ, expNablaDiff 0 i 0 x 0 = (-1 / 3 : ℝ) ^ i := by
    intro i
    rw [expNablaDiff_def, temperedNablaDiff_def, hwx, expWeight_self, inv_one, one_mul,
      congrFun (backwardDiff_iter_three_quarters_pow i) 0, Real.rpow_zero, mul_one]
  have hconv : ∀ z : ℂ, ‖z - 1‖ < 4 / 3 → nablaLaplaceSummable 0 x z := by
    intro z hz
    rw [nablaLaplaceSummable_iff]
    have hlt : ‖((3 / 4 : ℝ) : ℂ) * (1 - z)‖ < 1 := by
      rw [norm_mul, Complex.norm_real, norm_sub_rev, Real.norm_of_nonneg (by norm_num)]
      linarith
    refine ((summable_geometric_iff_norm_lt_one.mpr hlt).mul_left
      ((3 / 4 : ℝ) : ℂ)).congr fun j ↦ ?_
    dsimp only [x]
    rw [zero_add, Real.rpow_natCast, pow_succ, mul_pow]
    push_cast; ring
  have hs_min : ‖s - 1‖ < min (4 / 3) |1 - (0 : ℝ)| := by
    rw [show s - 1 = ((-3 / 4 : ℝ) : ℂ) by dsimp [s]; push_cast; ring, Complex.norm_real]
    norm_num
  have hdiv_frac : ∀ i : ℕ, 1 ≤
      ‖(1 / (1 - ((0 : ℝ) : ℂ))) *
        (1 / (((s - ((0 : ℝ) : ℂ)) / (1 - ((0 : ℝ) : ℂ))) ^
          (((i : ℝ) - 1 / 2 + 1 : ℝ) : ℂ))) *
        (expNablaDiff 0 i 0 x 0 : ℂ)‖ := by
    intro i
    have hu : (s - ((0 : ℝ) : ℂ)) / (1 - ((0 : ℝ) : ℂ)) = ((1 / 4 : ℝ) : ℂ) := by
      dsimp [s]; norm_num
    have hsqrt : (1 / 4 : ℝ) ^ (1 / 2 : ℝ) = 1 / 2 := by
      rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ (2 : ℝ) by norm_num,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      norm_num
    have hpow_i : (1 / 4 : ℝ) ^ (((i : ℝ) - 1 / 2 + 1 : ℝ)) =
        (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ i := by
      rw [show (i : ℝ) - 1 / 2 + 1 = (1 / 2 : ℝ) + (i : ℝ) by ring,
        Real.rpow_add (by norm_num : (0 : ℝ) < 1 / 4), hsqrt, Real.rpow_natCast]
    rw [hu, hd i, ← Complex.ofReal_cpow (by norm_num : (0 : ℝ) ≤ 1 / 4), hpow_i]
    have hinside :
        (1 / (1 - ((0 : ℝ) : ℂ))) *
            (1 / ((((1 / 2 : ℝ) * (1 / 4 : ℝ) ^ i : ℝ) : ℂ))) *
            ((((-1 / 3 : ℝ) ^ i : ℝ)) : ℂ) =
          (((2 * (-4 / 3 : ℝ) ^ i : ℝ)) : ℂ) := by
      push_cast
      rw [div_pow, one_pow]
      have hmul : (4 : ℂ) ^ i * (-1 / 3 : ℂ) ^ i = (-4 / 3 : ℂ) ^ i := by
        rw [← mul_pow]; norm_num
      field_simp
      linear_combination hmul
    rw [hinside, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_pow,
      show |(2 : ℝ)| = 2 by norm_num, show |(-4 / 3 : ℝ)| = 4 / 3 by norm_num]
    have hge1 : (1 : ℝ) ≤ (4 / 3 : ℝ) ^ i := one_le_pow₀ (by norm_num)
    linarith
  refine ⟨hx_tay, by rwa [hwx], by norm_num, by norm_num, le_refl 1, hIoo,
    notMem_posInts_of_mem_Ioo hIoo, hconv, hs_min, ?_, not_summable_of_one_le_norm hdiv_frac,
    not_summable_of_one_le_norm fun m ↦ hdiv_frac (m + 1)⟩
  refine not_summable_of_one_le_norm fun m ↦ ?_
  have hu : (s - ((0 : ℝ) : ℂ)) / (1 - ((0 : ℝ) : ℂ)) = ((1 / 4 : ℝ) : ℂ) := by
    dsimp [s]; norm_num
  rw [hu, hd (m + 1)]
  have hinside :
      (1 / (1 - ((0 : ℝ) : ℂ))) * (1 / (((1 / 4 : ℝ) : ℂ) ^ (m + 1))) *
          ((((-1 / 3 : ℝ) ^ (m + 1) : ℝ)) : ℂ) =
        ((((-4 / 3 : ℝ) ^ (m + 1) : ℝ)) : ℂ) := by
    push_cast
    rw [sub_zero, div_one, one_mul, div_pow, one_pow, one_div_one_div, ← mul_pow]
    norm_num
  rw [hinside, Complex.norm_real, Real.norm_eq_abs, abs_pow,
    show |(-4 / 3 : ℝ)| = 4 / 3 by norm_num]
  exact one_le_pow₀ (by norm_num)

/-- Concrete intended-domain joint non-vacuity witness (`a = 0`, `lam = -1`, `n = 2`,
`α = 3 / 2 ∈ (1, 2)`, `r = 8 / 3`, `s = 3 / 2`, `x(t) = (3 / 8)^t`): `x` has infinitely many
nonzero exponentially tempered initial differences `expNablaDiff 0 i (-1) x 0 = (-1 / 3)^i ≠ 0`
and simultaneously satisfies `HasNablaTaylorSeriesAt`, open-disk nabla Laplace summability, the
Fubini majorant summability condition, and uniform inverse-weight boundedness. -/
theorem intended_domain_joint_nonvacuity_witness :
    let a : ℝ := 0
    let lam : ℝ := -1
    let n : ℕ := 2
    let α : ℝ := 3 / 2
    let r : ℝ := 8 / 3
    let s : ℂ := ((3 / 2 : ℝ) : ℂ)
    let x : ℝ → ℝ := fun t ↦ (3 / 8 : ℝ) ^ t
    1 ≤ n ∧
      α ∈ Set.Ioo ((n : ℝ) - 1) (n : ℝ) ∧
      α ∉ posInts ∧
      lam ≠ 1 ∧ lam ≠ 0 ∧ 0 < r ∧ s ≠ 1 ∧
      ‖s - 1‖ < min r |1 - lam| ∧
      (∀ i : ℕ, expNablaDiff a i lam x a = (-1 / 3 : ℝ) ^ i ∧ expNablaDiff a i lam x a ≠ 0) ∧
      HasNablaTaylorSeriesAt a (fun k ↦ expWeight a lam k * x k) ∧
      (∀ z : ℂ, ‖z - 1‖ < r → nablaLaplaceSummable a x z) ∧
      Summable (fun i : ℕ ↦ |expNablaDiff a i lam x a| / (1 - ‖s - 1‖ / |1 - lam|) ^ i) ∧
      (∀ m : ℕ, |(expWeight a lam (a + 1 + (m : ℝ)))⁻¹| ≤ 1) := by
  intro a lam n α r s x
  have hIoo : α ∈ Set.Ioo ((n : ℝ) - 1) (n : ℝ) := by
    dsimp [α, n]; rw [Set.mem_Ioo]; norm_num
  have hwx : (fun k : ℝ ↦ expWeight a lam k * x k) = fun k : ℝ ↦ (3 / 4 : ℝ) ^ k := by
    ext k
    dsimp only [a, lam, x]
    rw [expWeight_def, sub_zero, show (1 : ℝ) - (-1) = 2 by ring,
      ← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : (0 : ℝ) ≤ 3 / 8)]
    norm_num
  have hd : ∀ i : ℕ, expNablaDiff a i lam x a = (-1 / 3 : ℝ) ^ i := by
    intro i
    rw [expNablaDiff_def, temperedNablaDiff_def, hwx, expWeight_self, inv_one, one_mul]
    dsimp only [a]
    rw [congrFun (backwardDiff_iter_three_quarters_pow i) 0, Real.rpow_zero, mul_one]
  have hs_norm : ‖s - 1‖ = 1 / 2 := by
    rw [show s - 1 = ((1 / 2 : ℝ) : ℂ) by dsimp [s]; push_cast; ring, Complex.norm_real]
    norm_num
  have hconv : ∀ z : ℂ, ‖z - 1‖ < r → nablaLaplaceSummable a x z := by
    intro z hz
    rw [nablaLaplaceSummable_iff]
    have hlt : ‖((3 / 8 : ℝ) : ℂ) * (1 - z)‖ < 1 := by
      rw [norm_mul, Complex.norm_real, norm_sub_rev, Real.norm_of_nonneg (by norm_num)]
      dsimp [r] at hz
      linarith
    refine ((summable_geometric_iff_norm_lt_one.mpr hlt).mul_left
      ((3 / 8 : ℝ) : ℂ)).congr fun j ↦ ?_
    dsimp only [a, x]
    rw [zero_add, Real.rpow_natCast, pow_succ, mul_pow]
    push_cast; ring
  have hmaj : Summable (fun i : ℕ ↦
      |expNablaDiff a i lam x a| / (1 - ‖s - 1‖ / |1 - lam|) ^ i) := by
    refine (summable_geometric_of_lt_one (r := 4 / 9) (by norm_num) (by norm_num)).congr fun i ↦ ?_
    rw [hd i, hs_norm, abs_pow, show |(-1 / 3 : ℝ)| = 1 / 3 by norm_num,
      show |1 - lam| = 2 by dsimp [lam]; norm_num,
      show (1 : ℝ) - (1 / 2 : ℝ) / 2 = 3 / 4 by norm_num, ← div_pow]
    norm_num
  have hbdd : ∀ m : ℕ, |(expWeight a lam (a + 1 + (m : ℝ)))⁻¹| ≤ 1 := by
    intro m
    have hidx : a + 1 + (m : ℝ) = a + (((m + 1 : ℕ) : ℤ) : ℝ) := by push_cast; ring
    rw [hidx, expWeight_add_intCast, zpow_natCast, abs_inv, abs_pow,
      show |1 - lam| = 2 by dsimp [lam]; norm_num]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  refine ⟨by dsimp [n]; omega, hIoo, notMem_posInts_of_mem_Ioo hIoo,
    by dsimp [lam]; norm_num, by dsimp [lam]; norm_num, by dsimp [r]; norm_num,
    by dsimp [s]; norm_num, ?_, fun i ↦ ⟨hd i, by rw [hd i]; exact pow_ne_zero i (by norm_num)⟩,
    by dsimp only [a]; rw [hwx]; exact hasNablaTaylorSeriesAt_three_quarters_pow,
    hconv, hmaj, hbdd⟩
  rw [hs_norm]
  dsimp [r, lam]
  norm_num

end Papers.arxiv_2302_04674
