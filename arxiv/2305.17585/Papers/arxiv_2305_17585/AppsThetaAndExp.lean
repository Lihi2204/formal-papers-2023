module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. Vignat, M. Milgram, "Curious
   multisection identities by index factorization", arXiv:2305.17585,
   https://arxiv.org/abs/2305.17585. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.HyperbolicCotangent

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.ModularForms.Discriminant
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2305_17585.Basic
import Papers.arxiv_2305_17585.GeneratingAndQCalculus
import TauCeti.Analysis.Complex.Sqrt

/-!
# Section 8.5 and Appendix A: Infinite Product Study and Hyperbolic Series

Formalization of Section 8.5 (`main.tex:1420–1492`) and Appendix A (`main.tex:1714–1747`) of
C. Vignat and M. Milgram, *A curious multisection identity by index factorization*
(`arXiv:2305.17585`), under standard Lean axioms. Sections 8.6 and 8.7 are formalized in
`Papers/arxiv_2305_17585/AppsReciprocal.lean` and
`Papers/arxiv_2305_17585/AppsBernoulliAndTheta.lean`.

## Main declarations and source correspondence

- Section 8.5 (`main.tex:1420–1492`) and Appendix A (`main.tex:1714–1747`):
  - `\eqref{H1a}` (`main.tex:1429–1432`, Hansen Eq. (89.21.4)):
    `hasProd_one_add_exp_neg_pi_odd_from_zero`, `hasProd_one_add_exp_neg_pi_odd`
    (proved from `ModularForm.eta_comp_eq_csqrt_I_inv` at `(1 + I) / 2`).
  - `\eqref{Ls3B}` (`main.tex:1435–1440`): `hasSum_exp_neg_pi_div_sinh_two_pow`.
  - `\eqref{H25p1p1}` (`main.tex:1443–1446`, Hansen Eq. (25.1.1)):
    `hasSum_inv_sinh_mul_two_pow`, `hasSum_inv_sinh_two_mul_pi_two_pow`.
  - `\eqref{Ls3D}`, `\eqref{Ls3E}`, `\eqref{Ls3F}` (`main.tex:1450–1467`):
    `hasSum_alt_exp_mul_coth_div`, `tsum_alt_exp_div_sinh_eq`, `hasSum_alt_exp_div_sinh`.
  - `\eqref{H1Lb}`, `\eqref{H1Ld}` (`main.tex:1474–1484`):
    `hasSum_exp_qTwo_triple`, `hasSum_alt_div_tsum_two_pow_exp_div_cosh`.
  - Appendix A `\eqref{AltEq}` (`main.tex:1730–1746`) and `\eqref{Cj}` (`main.tex:1488–1491`):
    `hasSum_two_pow_succ_div_pow_add_one`, `hasSum_two_pow_succ_div_pow_add_one_real`,
    `hasSum_two_pow_mul_exp_div_cosh`, `hasSum_two_pow_mul_exp_pi_div_cosh`.

## Formalization Notes

None in Section 8.5 and Appendix A.
-/

public section

namespace Papers.arxiv_2305_17585

open Filter Finset
open scoped Real Topology

/-! ### Section 8.5 & Appendix A: Infinite Product Study and Hyperbolic Series -/

section InfiniteProductStudy

private lemma exp_neg_pi_lt_one : Real.exp (-π) < 1 :=
  Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr Real.pi_pos)

private lemma multipliable_one_add_exp_neg_pi_odd :
    Multipliable (fun m : ℕ ↦ 1 + Real.exp (-π * (2 * (m : ℝ) + 1))) := by
  have hsum : Summable (fun m : ℕ ↦ Real.exp (-π * (2 * (m : ℝ) + 1))) := by
    have hg : Summable (fun m : ℕ ↦ Real.exp (-π) * (Real.exp (-2 * π)) ^ m) :=
      (summable_geometric_of_lt_one (Real.exp_pos _).le
        (Real.exp_lt_one_iff.mpr (by linarith [Real.pi_pos]))).mul_left _
    refine hg.congr fun m ↦ ?_
    rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
  exact Real.multipliable_one_add_of_summable hsum

private lemma tprod_one_add_exp_neg_pi_odd_pos :
    0 < ∏' m : ℕ, (1 + Real.exp (-π * (2 * (m : ℝ) + 1))) := by
  have h := multipliable_one_add_exp_neg_pi_odd.hasProd
  have hge : ∀ s : Finset ℕ, (1 : ℝ) ≤ ∏ m ∈ s, (1 + Real.exp (-π * (2 * (m : ℝ) + 1))) :=
    fun s ↦ Finset.one_le_prod₀ fun m _ ↦ by linarith [Real.exp_pos (-π * (2 * (m : ℝ) + 1))]
  exact lt_of_lt_of_le zero_lt_one (ge_of_tendsto' h hge)

private def nat_sum_nat_equiv : (ℕ ⊕ ℕ) ≃ ℕ where
  toFun := Sum.elim (fun m ↦ 2 * m) (fun m ↦ 2 * m + 1)
  invFun n := if Even n then Sum.inl (n / 2) else Sum.inr (n / 2)
  left_inv x := by
    cases x with
    | inl m =>
      have h : Even (2 * m) := ⟨m, by omega⟩
      simp [h]
    | inr m =>
      have h : ¬ Even (2 * m + 1) := by rw [Nat.not_even_iff_odd]; exact ⟨m, rfl⟩
      simp [h, show (2 * m + 1) / 2 = m by omega]
  right_inv n := by
    by_cases h : Even n
    · obtain ⟨k, rfl⟩ := h; simp; omega
    · simp only [h, ↓reduceIte, Sum.elim_inr]
      rw [Nat.not_even_iff_odd] at h; obtain ⟨k, rfl⟩ := h; omega

private lemma eta_tprod_half_one_add_I :
    ∏' n : ℕ, (1 - ModularForm.eta_q n ((1 + Complex.I) / 2)) =
      ((∏' m : ℕ, (1 + Real.exp (-π * (2 * (m : ℝ) + 1))) : ℝ) : ℂ) *
        ∏' n : ℕ, (1 - ModularForm.eta_q n Complex.I) := by
  have hq1 : Complex.exp (2 * π * Complex.I * ((1 + Complex.I) / 2)) =
      -((Real.exp (-π) : ℝ) : ℂ) := by
    rw [show 2 * (π : ℂ) * Complex.I * ((1 + Complex.I) / 2) =
      (π : ℂ) * Complex.I + ((-π : ℝ) : ℂ) by
      push_cast; linear_combination (π : ℂ) * Complex.I_sq]
    rw [Complex.exp_add, Complex.exp_pi_mul_I, Complex.ofReal_exp]; ring
  have hq2 : Complex.exp (2 * π * Complex.I * Complex.I) = ((Real.exp (-2 * π) : ℝ) : ℂ) := by
    rw [show 2 * (π : ℂ) * Complex.I * Complex.I = ((-2 * π : ℝ) : ℂ) by
      push_cast; linear_combination 2 * (π : ℂ) * Complex.I_sq, Complex.ofReal_exp]
  have hodd : HasProd (fun m : ℕ ↦ 1 - ModularForm.eta_q (2 * m) ((1 + Complex.I) / 2))
      ((∏' m : ℕ, (1 + Real.exp (-π * (2 * (m : ℝ) + 1))) : ℝ) : ℂ) := by
    have hC : HasProd (fun m : ℕ ↦ ((1 + Real.exp (-π * (2 * (m : ℝ) + 1)) : ℝ) : ℂ))
        ((∏' m : ℕ, (1 + Real.exp (-π * (2 * (m : ℝ) + 1))) : ℝ) : ℂ) :=
      multipliable_one_add_exp_neg_pi_odd.hasProd.map
        (Complex.ofRealHom : ℝ →* ℂ) Complex.continuous_ofReal
    refine hC.congr_fun fun m ↦ ?_
    rw [ModularForm.eta_q_eq_pow, hq1, neg_pow, Odd.neg_one_pow ⟨m, rfl⟩,
      ← Complex.ofReal_pow, ← Real.exp_nat_mul]
    have harg : ((2 * m + 1 : ℕ) : ℝ) * -π = -π * (2 * (m : ℝ) + 1) := by push_cast; ring
    rw [harg]
    push_cast
    ring
  have heven : HasProd (fun m : ℕ ↦ 1 - ModularForm.eta_q (2 * m + 1) ((1 + Complex.I) / 2))
      (∏' n : ℕ, (1 - ModularForm.eta_q n Complex.I)) := by
    have hm : Multipliable (fun n : ℕ ↦ 1 - ModularForm.eta_q n Complex.I) := by
      have hz : Complex.I ∈ UpperHalfPlane.upperHalfPlaneSet := by
        simp [UpperHalfPlane.upperHalfPlaneSet]
      exact ModularForm.multipliableLocallyUniformlyOn_eta.multipliable hz
    refine hm.hasProd.congr_fun fun m ↦ ?_
    rw [ModularForm.eta_q_eq_pow, ModularForm.eta_q_eq_pow, hq1, hq2, neg_pow,
      Even.neg_one_pow ⟨m + 1, by omega⟩, one_mul, ← Complex.ofReal_pow, ← Complex.ofReal_pow,
      ← Real.exp_nat_mul, ← Real.exp_nat_mul]
    congr 3; push_cast; ring
  have hsum := (nat_sum_nat_equiv.hasProd_iff (f := fun n ↦
    1 - ModularForm.eta_q n ((1 + Complex.I) / 2))).mp (hodd.sum heven)
  exact hsum.tprod_eq

private lemma norm_eta_neg_one_add_I :
    ‖ModularForm.eta (-1 + Complex.I)‖ = ‖ModularForm.eta Complex.I‖ := by
  have hq : ∀ n : ℕ, ModularForm.eta_q n (-1 + Complex.I) = ModularForm.eta_q n Complex.I := by
    intro n
    rw [ModularForm.eta_q_eq_pow, ModularForm.eta_q_eq_pow]
    congr 1
    rw [show 2 * (π : ℂ) * Complex.I * (-1 + Complex.I) =
      2 * (π : ℂ) * Complex.I * Complex.I - 2 * (π : ℂ) * Complex.I by ring,
      Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one]
  simp only [ModularForm.eta, hq, norm_mul, Function.Periodic.norm_qParam]
  simp

/-- The $m \ge 0$ form of `\eqref{H1a}` (`main.tex:1429–1432`, Hansen Eq. (89.21.4)):
$\prod_{m=0}^\infty (1 + e^{-\pi(2m+1)}) = 2^{1/4} e^{-\pi/24}$, proved via the $S$-transformation
of Dedekind's $\eta$-function (`ModularForm.eta_comp_eq_csqrt_I_inv`) at $z = (1 + i)/2$. -/
theorem hasProd_one_add_exp_neg_pi_odd_from_zero :
    HasProd (fun m : ℕ ↦ 1 + Real.exp (-π * (2 * (m : ℝ) + 1)))
      ((2 : ℝ) ^ (1 / 4 : ℝ) * Real.exp (-π / 24)) := by
  set z₀ : ℂ := (1 + Complex.I) / 2
  have hz₀ : z₀ ∈ UpperHalfPlane.upperHalfPlaneSet := by
    simp [UpperHalfPlane.upperHalfPlaneSet, z₀]
  have hinv : -1 / z₀ = -1 + Complex.I := by
    have hne : z₀ ≠ 0 := by intro h; simp [UpperHalfPlane.upperHalfPlaneSet, h] at hz₀
    rw [div_eq_iff hne]; simp only [z₀]; linear_combination -Complex.I_sq / 2
  have heta := ModularForm.eta_comp_eq_csqrt_I_inv hz₀
  simp only [Function.comp_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul, hinv] at heta
  have hnorm := congrArg norm heta
  rw [norm_eta_neg_one_add_I, norm_mul, norm_mul, norm_inv] at hnorm
  have hsqI : ‖Complex.sqrt Complex.I‖ = 1 := by
    have h2 : ‖Complex.sqrt Complex.I‖ ^ 2 = 1 := by
      rw [← norm_pow, Complex.sq_sqrt, Complex.norm_I]
    nlinarith [norm_nonneg (Complex.sqrt Complex.I)]
  have hnz₀ : ‖z₀‖ = (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by
    have hsq : ‖z₀‖ ^ 2 = (1 / 2 : ℝ) := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp [z₀]; ring
    have hrhs : ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 = (1 / 2 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    nlinarith [norm_nonneg z₀, Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (-(1 / 2 : ℝ))]
  have hsqz₀ : ‖Complex.sqrt z₀‖ = (2 : ℝ) ^ (-(1 / 4 : ℝ)) := by
    have hsq : ‖Complex.sqrt z₀‖ ^ 2 = (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by
      rw [← norm_pow, Complex.sq_sqrt, hnz₀]
    have hrhs : ((2 : ℝ) ^ (-(1 / 4 : ℝ))) ^ 2 = (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    nlinarith [norm_nonneg (Complex.sqrt z₀),
      Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (-(1 / 4 : ℝ))]
  rw [hsqI, inv_one, one_mul, hsqz₀] at hnorm
  have hnormI : ‖ModularForm.eta Complex.I‖ =
      Real.exp (-π / 12) * ‖∏' n : ℕ, (1 - ModularForm.eta_q n Complex.I)‖ := by
    simp only [ModularForm.eta, norm_mul, Function.Periodic.norm_qParam, Complex.I_im]
    congr 2; ring
  have hnormz₀ : ‖ModularForm.eta z₀‖ =
      Real.exp (-π / 24) * (∏' m : ℕ, (1 + Real.exp (-π * (2 * (m : ℝ) + 1)))) *
        ‖∏' n : ℕ, (1 - ModularForm.eta_q n Complex.I)‖ := by
    simp only [ModularForm.eta, z₀, eta_tprod_half_one_add_I, norm_mul,
      Function.Periodic.norm_qParam, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos tprod_one_add_exp_neg_pi_odd_pos]
    rw [← mul_assoc]; congr 2
    have him : ((1 + Complex.I) / 2).im = 1 / 2 := by simp
    rw [him]; congr 1; ring
  rw [hnormI, hnormz₀] at hnorm
  have hne : ‖∏' n : ℕ, (1 - ModularForm.eta_q n Complex.I)‖ ≠ 0 :=
    norm_ne_zero_iff.mpr
      (ModularForm.eta_tprod_ne_zero (by simp [UpperHalfPlane.upperHalfPlaneSet]))
  have hcancel : Real.exp (-π / 12) =
      (2 : ℝ) ^ (-(1 / 4 : ℝ)) * Real.exp (-π / 24) *
        (∏' m : ℕ, (1 + Real.exp (-π * (2 * (m : ℝ) + 1)))) := by
    apply mul_right_cancel₀ hne
    linarith
  have hval : ∏' m : ℕ, (1 + Real.exp (-π * (2 * (m : ℝ) + 1))) =
      (2 : ℝ) ^ (1 / 4 : ℝ) * Real.exp (-π / 24) := by
    have h2 : (2 : ℝ) ^ (1 / 4 : ℝ) * (2 : ℝ) ^ (-(1 / 4 : ℝ)) = 1 := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; norm_num
    have hexp : Real.exp (-π / 12) = Real.exp (-π / 24) * Real.exp (-π / 24) := by
      rw [← Real.exp_add]; congr 1; ring
    have hpos : Real.exp (-π / 24) ≠ 0 := (Real.exp_pos _).ne'
    have h1 : Real.exp (-π / 24) * ((2 : ℝ) ^ (1 / 4 : ℝ) * Real.exp (-π / 24)) =
        Real.exp (-π / 24) * ∏' m : ℕ, (1 + Real.exp (-π * (2 * (m : ℝ) + 1))) := by
      calc Real.exp (-π / 24) * ((2 : ℝ) ^ (1 / 4 : ℝ) * Real.exp (-π / 24))
          = (2 : ℝ) ^ (1 / 4 : ℝ) * Real.exp (-π / 12) := by rw [hexp]; ring
        _ = (2 : ℝ) ^ (1 / 4 : ℝ) * ((2 : ℝ) ^ (-(1 / 4 : ℝ)) * Real.exp (-π / 24) *
              ∏' m : ℕ, (1 + Real.exp (-π * (2 * (m : ℝ) + 1)))) := by rw [hcancel]
        _ = ((2 : ℝ) ^ (1 / 4 : ℝ) * (2 : ℝ) ^ (-(1 / 4 : ℝ))) * Real.exp (-π / 24) *
              ∏' m : ℕ, (1 + Real.exp (-π * (2 * (m : ℝ) + 1))) := by ring
        _ = Real.exp (-π / 24) * ∏' m : ℕ, (1 + Real.exp (-π * (2 * (m : ℝ) + 1))) := by
              rw [h2, one_mul]
    exact (mul_left_cancel₀ hpos h1).symm
  rw [← hval]
  exact multipliable_one_add_exp_neg_pi_odd.hasProd

/-- Section 8.5, `\eqref{H1a}` (`main.tex:1429–1432`, Hansen Eq. (89.21.4)):
$\prod_{m=1}^\infty (1 + e^{-\pi(2m+1)}) = \frac{2^{1/4} e^{-\pi/24}}{1 + e^{-\pi}}$. -/
theorem hasProd_one_add_exp_neg_pi_odd :
    HasProd (fun m : ℕ ↦ 1 + Real.exp (-π * (2 * ((m : ℝ) + 1) + 1)))
      ((2 : ℝ) ^ (1 / 4 : ℝ) * Real.exp (-π / 24) / (1 + Real.exp (-π))) := by
  set P₀ : ℝ := (2 : ℝ) ^ (1 / 4 : ℝ) * Real.exp (-π / 24)
  have hP₀ : 0 < P₀ := by positivity
  have hlog : HasSum (fun m : ℕ ↦ Real.log (1 + Real.exp (-π * (2 * (m : ℝ) + 1))))
      (Real.log P₀) := by
    have hcont := (Real.continuousAt_log hP₀.ne').tendsto.comp
      hasProd_one_add_exp_neg_pi_odd_from_zero
    refine hcont.congr fun s ↦ ?_
    dsimp only [Function.comp_def]
    rw [Real.log_prod fun m _ ↦ by positivity]
  have hshift := (hasSum_nat_add_iff' 1).mpr hlog
  simp only [Finset.sum_range_one, Nat.cast_zero, mul_zero, zero_add, mul_one] at hshift
  have hdiv : Real.log P₀ - Real.log (1 + Real.exp (-π)) =
      Real.log (P₀ / (1 + Real.exp (-π))) :=
    (Real.log_div hP₀.ne' (by positivity)).symm
  rw [hdiv] at hshift
  have hexp := hshift.rexp
  rw [Real.exp_log (by positivity)] at hexp
  refine hexp.congr_fun fun m ↦ ?_
  dsimp only [Function.comp_def]
  rw [Real.exp_log (by positivity)]
  push_cast
  rfl

private lemma hasSum_log_one_add_neg_alt {r : ℝ} (hr : |r| < 1) :
    HasSum (fun k : ℕ ↦ -((-1 : ℝ) ^ (k + 1) * r ^ (k + 1) / ((k : ℝ) + 1)))
      (Real.log (1 + r)) := by
  have h := (Real.hasSum_pow_div_log_of_abs_lt_one (x := -r) (by simpa [abs_neg] using hr)).neg
  rw [sub_neg_eq_add, neg_neg] at h
  refine h.congr_fun fun k ↦ ?_
  rw [neg_pow]
  ring

private lemma summable_exp_triple_baseTwo :
    Summable (fun t : (ℕ × ℕ) × ℕ ↦
      Real.exp (-((t.2 : ℝ) + 1) * π * (2 * (((2 * t.1.2 + 1) * 2 ^ t.1.1 : ℕ) : ℝ) + 1))) := by
  have hbound : Summable (fun t : (ℕ × ℕ) × ℕ ↦
      Real.exp (-π * ((t.2 : ℝ) + 1)) * Real.exp (-π * (2 * (t.1.2 : ℝ) + 1)) *
        Real.exp (-π * (2 : ℝ) ^ t.1.1)) := by
    have hk : Summable (fun k : ℕ ↦ Real.exp (-π * ((k : ℝ) + 1))) := by
      have hg := (summable_geometric_of_lt_one (Real.exp_pos (-π)).le exp_neg_pi_lt_one).mul_left
        (Real.exp (-π))
      refine hg.congr fun k ↦ ?_; rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
    have hn : Summable (fun n : ℕ ↦ Real.exp (-π * (2 * (n : ℝ) + 1))) := by
      have hg := (summable_geometric_of_lt_one (Real.exp_pos (-2 * π)).le
        (Real.exp_lt_one_iff.mpr (by linarith [Real.pi_pos]))).mul_left (Real.exp (-π))
      refine hg.congr fun n ↦ ?_; rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
    have hj : Summable (fun j : ℕ ↦ Real.exp (-π * (2 : ℝ) ^ j)) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le) (fun j ↦ ?_)
        (summable_geometric_of_lt_one (Real.exp_pos (-π)).le exp_neg_pi_lt_one)
      rw [← Real.exp_nat_mul]
      apply Real.exp_le_exp.mpr
      have h2j : (j : ℝ) ≤ (2 : ℝ) ^ j := by exact_mod_cast (Nat.lt_two_pow_self (n := j)).le
      nlinarith [Real.pi_pos]
    have hjn : Summable (fun p : ℕ × ℕ ↦
        Real.exp (-π * (2 * (p.2 : ℝ) + 1)) * Real.exp (-π * (2 : ℝ) ^ p.1)) :=
      (hj.mul_of_nonneg hn (fun _ ↦ (Real.exp_pos _).le) (fun _ ↦ (Real.exp_pos _).le)).congr
        fun p ↦ mul_comm _ _
    exact (hjn.mul_of_nonneg hk (fun _ ↦ by positivity) (fun _ ↦ (Real.exp_pos _).le)).congr
      fun t ↦ by ring
  refine Summable.of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le) (fun ⟨⟨j, n⟩, k⟩ ↦ ?_) hbound
  rw [← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  push_cast
  have h1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith
  have h2 : (1 : ℝ) ≤ 2 * (n : ℝ) + 1 := by linarith
  have h3 : (1 : ℝ) ≤ (2 : ℝ) ^ j := by exact_mod_cast Nat.one_le_two_pow
  have hmul : (2 * (n : ℝ) + 1) + (2 : ℝ) ^ j ≤ 2 * ((2 * (n : ℝ) + 1) * (2 : ℝ) ^ j) := by
    nlinarith
  have hprod : (2 * (n : ℝ) + 1) + (2 : ℝ) ^ j ≤
      ((k : ℝ) + 1) * (2 * ((2 * (n : ℝ) + 1) * (2 : ℝ) ^ j)) := by nlinarith
  nlinarith [Real.pi_pos]

private lemma hasSum_exp_odd_two_pow (u : ℝ) (hu : 0 < u) :
    HasSum (fun n : ℕ ↦ Real.exp (-u * (2 * (n : ℝ) + 1))) (1 / (2 * Real.sinh u)) := by
  have hlt : Real.exp (-2 * u) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hg := (hasSum_geometric_of_lt_one (Real.exp_pos _).le hlt).mul_left (Real.exp (-u))
  have hval : Real.exp (-u) * (1 - Real.exp (-2 * u))⁻¹ = 1 / (2 * Real.sinh u) := by
    rw [Real.sinh_eq]
    have hne : Real.exp u - Real.exp (-u) ≠ 0 := by
      have : Real.exp (-u) < Real.exp u := Real.exp_lt_exp.mpr (by linarith)
      linarith
    have heq : Real.exp (-u) * (Real.exp u - Real.exp (-u)) = 1 - Real.exp (-2 * u) := by
      rw [mul_sub, ← Real.exp_add, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
      congr 2; ring
    rw [← heq]
    field_simp [hne, (Real.exp_pos (-u)).ne']
  rw [hval] at hg
  refine hg.congr_fun fun n ↦ ?_
  rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring

private noncomputable def baseTwoOddEquiv : ℕ × ℕ ≃ ℕ where
  toFun p := (2 * p.2 + 1) * 2 ^ p.1 - 1
  invFun m :=
    let t := (baseFactorEquiv 2 (by decide)).symm ⟨m + 1, Nat.succ_pos m⟩
    (t.1, t.2.2)
  left_inv := fun ⟨j, n⟩ ↦ by
    have hpos : 1 ≤ (2 * n + 1) * 2 ^ j := Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos two_pos)
    have hsub : (⟨(2 * n + 1) * 2 ^ j - 1 + 1, Nat.succ_pos _⟩ : {m : ℕ // 1 ≤ m}) =
        baseFactorEquiv 2 (by decide) (j, ⟨1, by decide⟩, n) := by
      apply Subtype.ext
      rw [baseFactorEquiv_apply]
      dsimp only
      rw [show 2 * (n + 1) - 1 = 2 * n + 1 by omega, Nat.sub_add_cancel hpos]
    dsimp only
    rw [hsub, Equiv.symm_apply_apply]
  right_inv m := by
    set t := (baseFactorEquiv 2 (by decide)).symm ⟨m + 1, Nat.succ_pos m⟩
    have hr : t.2.1 = ⟨1, by decide⟩ := Subtype.ext (by have h := t.2.1.2; dsimp only at h ⊢; omega)
    have happ := congrArg Subtype.val
      ((baseFactorEquiv 2 (by decide)).apply_symm_apply ⟨m + 1, Nat.succ_pos m⟩)
    rw [baseFactorEquiv_apply] at happ
    have hr1 : t.2.1.1 = 1 := congrArg Subtype.val hr
    rw [hr1] at happ
    have heq : (2 * t.2.2 + 1) * 2 ^ t.1 = m + 1 := by
      have h1 : 2 * (t.2.2 + 1) - 1 = 2 * t.2.2 + 1 := by omega
      rw [← h1]
      exact happ
    dsimp only
    rw [heq]
    simp

/-- Section 8.5, `\eqref{Ls3B}` (`main.tex:1435–1440`): double hyperbolic series from the
`q = 1` multisection of `\eqref{H1a}`. -/
theorem hasSum_exp_neg_pi_div_sinh_two_pow :
    HasSum (fun p : ℕ × ℕ ↦
      Real.exp (-((p.2 : ℝ) + 1) * π) * (-1 : ℝ) ^ (p.2 + 1) /
        (((p.2 : ℝ) + 1) * Real.sinh (2 * ((p.2 : ℝ) + 1) * π * (2 : ℝ) ^ p.1)))
      (-2 * Real.log ((2 : ℝ) ^ (1 / 4 : ℝ) * Real.exp (-π / 24) / (1 + Real.exp (-π)))) := by
  set P : ℝ := (2 : ℝ) ^ (1 / 4 : ℝ) * Real.exp (-π / 24) / (1 + Real.exp (-π))
  have hP : 0 < P := by positivity
  have hlog : HasSum (fun m : ℕ ↦ Real.log (1 + Real.exp (-π * (2 * ((m : ℝ) + 1) + 1))))
      (Real.log P) := by
    have hcont := (Real.continuousAt_log hP.ne').tendsto.comp hasProd_one_add_exp_neg_pi_odd
    refine hcont.congr fun s ↦ ?_
    dsimp only [Function.comp_def]
    rw [Real.log_prod fun m _ ↦ by positivity]
  have hdissect : HasSum (fun p : ℕ × ℕ ↦
      Real.log (1 + Real.exp (-π * (2 * (((2 * p.2 + 1) * 2 ^ p.1 : ℕ) : ℝ) + 1))))
      (Real.log P) := by
    refine ((baseTwoOddEquiv.hasSum_iff).mpr hlog).congr_fun fun p ↦ ?_
    have hpos : 1 ≤ (2 * p.2 + 1) * 2 ^ p.1 := Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos two_pos)
    have hcast : ((baseTwoOddEquiv p : ℕ) : ℝ) + 1 = (((2 * p.2 + 1) * 2 ^ p.1 : ℕ) : ℝ) := by
      simp only [baseTwoOddEquiv, Equiv.coe_fn_mk]
      exact_mod_cast Nat.sub_add_cancel hpos
    simp only [Function.comp_def, hcast]
  let f : (ℕ × ℕ) × ℕ → ℝ := fun x ↦
    -((-1 : ℝ) ^ (x.2 + 1) / ((x.2 : ℝ) + 1) *
      Real.exp (-((x.2 : ℝ) + 1) * π * (2 * (((2 * x.1.2 + 1) * 2 ^ x.1.1 : ℕ) : ℝ) + 1)))
  have hf_summ : Summable f := by
    refine Summable.of_norm_bounded summable_exp_triple_baseTwo fun ⟨⟨j, n⟩, k⟩ ↦ ?_
    simp only [f, Real.norm_eq_abs, abs_neg, abs_mul, abs_div, abs_pow, abs_neg, abs_one,
      one_pow, abs_of_pos (Real.exp_pos _), abs_of_pos (by positivity : (0 : ℝ) < (k : ℝ) + 1)]
    have hle : (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    nlinarith [Real.exp_pos (-((k : ℝ) + 1) * π * (2 * (((2 * n + 1) * 2 ^ j : ℕ) : ℝ) + 1))]
  have hf_sum : HasSum f (Real.log P) := by
    have hfib := hf_summ.hasSum.prod_fiberwise
      (g := fun p : ℕ × ℕ ↦
        Real.log (1 + Real.exp (-π * (2 * (((2 * p.2 + 1) * 2 ^ p.1 : ℕ) : ℝ) + 1))))
      fun p : ℕ × ℕ ↦ ?_
    · exact (hdissect.unique hfib) ▸ hf_summ.hasSum
    · have hr : |Real.exp (-π * (2 * (((2 * p.2 + 1) * 2 ^ p.1 : ℕ) : ℝ) + 1))| < 1 := by
        rw [abs_of_pos (Real.exp_pos _), Real.exp_lt_one_iff]
        have hpos : (0 : ℝ) < 2 * (((2 * p.2 + 1) * 2 ^ p.1 : ℕ) : ℝ) + 1 := by positivity
        nlinarith [Real.pi_pos]
      refine (hasSum_log_one_add_neg_alt hr).congr_fun fun k ↦ ?_
      simp only [f]
      rw [← Real.exp_nat_mul]
      have harg : ((k + 1 : ℕ) : ℝ) * (-π * (2 * (((2 * p.2 + 1) * 2 ^ p.1 : ℕ) : ℝ) + 1)) =
          -((k : ℝ) + 1) * π * (2 * (((2 * p.2 + 1) * 2 ^ p.1 : ℕ) : ℝ) + 1) := by
        push_cast; ring
      rw [harg]; ring
  let e : (ℕ × ℕ) × ℕ ≃ (ℕ × ℕ) × ℕ :=
    ⟨fun x ↦ ((x.1.1, x.2), x.1.2), fun x ↦ ((x.1.1, x.2), x.1.2),
      fun ⟨⟨_, _⟩, _⟩ ↦ rfl, fun ⟨⟨_, _⟩, _⟩ ↦ rfl⟩
  have hf_swap : HasSum (f ∘ e.symm) (Real.log P) := (e.symm.hasSum_iff).mpr hf_sum
  have houter := hf_swap.prod_fiberwise fun p : ℕ × ℕ ↦ by
    have hu : 0 < 2 * ((p.2 : ℝ) + 1) * π * (2 : ℝ) ^ p.1 := by positivity
    have hinner := (hasSum_exp_odd_two_pow _ hu).mul_left
      (-((-1 : ℝ) ^ (p.2 + 1) / ((p.2 : ℝ) + 1) * Real.exp (-((p.2 : ℝ) + 1) * π)))
    refine hinner.congr_fun fun n ↦ ?_
    simp only [Function.comp_def, e, f, Equiv.coe_fn_symm_mk]
    have hexp : Real.exp (-((p.2 : ℝ) + 1) * π) *
        Real.exp (-(2 * ((p.2 : ℝ) + 1) * π * (2 : ℝ) ^ p.1) * (2 * (n : ℝ) + 1)) =
        Real.exp (-((p.2 : ℝ) + 1) * π * (2 * (((2 * n + 1) * 2 ^ p.1 : ℕ) : ℝ) + 1)) := by
      rw [← Real.exp_add]; congr 1; push_cast; ring
    rw [← hexp]; ring
  have hmul := houter.mul_left (-2 : ℝ)
  refine hmul.congr_fun fun p ↦ ?_
  have hne : Real.sinh (2 * ((p.2 : ℝ) + 1) * π * (2 : ℝ) ^ p.1) ≠ 0 :=
    (Real.sinh_pos_iff.mpr (by positivity)).ne'
  have hk : ((p.2 : ℝ) + 1) ≠ 0 := by positivity
  field_simp [hne, hk]

private lemma coth_sub_coth_two_mul {u : ℝ} (hu : u ≠ 0) :
    Real.coth u - Real.coth (2 * u) = 1 / Real.sinh (2 * u) := by
  have hs : Real.sinh u ≠ 0 := Real.sinh_ne_zero.mpr hu
  have hc : Real.cosh u ≠ 0 := (Real.cosh_pos u).ne'
  have hs2 : Real.sinh (2 * u) ≠ 0 := Real.sinh_ne_zero.mpr (mul_ne_zero two_ne_zero hu)
  rw [Real.coth_def, Real.coth_def, Real.sinh_two_mul, Real.cosh_two_mul]
  have hsq : Real.cosh u ^ 2 - Real.sinh u ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq u
  field_simp [hs, hc]
  nlinarith

private lemma coth_two_mul_add_inv_sinh {u : ℝ} (hu : u ≠ 0) :
    Real.coth (2 * u) + (Real.sinh (2 * u))⁻¹ = Real.coth u := by
  have h := coth_sub_coth_two_mul hu
  rw [one_div] at h
  linarith

/-- General form of `\eqref{H25p1p1}` (`main.tex:1443–1446`, Hansen Eq. (25.1.1)):
for $u > 0$, $\sum_{j=0}^\infty \mathrm{csch}(u \cdot 2^j) = \coth u - 1 + \mathrm{csch}\, u$. -/
theorem hasSum_inv_sinh_mul_two_pow {u : ℝ} (hu : 0 < u) :
    HasSum (fun j : ℕ ↦ 1 / Real.sinh (u * (2 : ℝ) ^ j))
      (Real.coth u - 1 + (Real.sinh u)⁻¹) := by
  have htail : HasSum (fun j : ℕ ↦ 1 / Real.sinh (u * (2 : ℝ) ^ (j + 1))) (Real.coth u - 1) := by
    rw [hasSum_iff_tendsto_nat_of_nonneg (fun j ↦ by
      exact div_nonneg zero_le_one (Real.sinh_pos_iff.mpr (by positivity)).le)]
    have hpart : ∀ N : ℕ,
        ∑ j ∈ Finset.range N, 1 / Real.sinh (u * (2 : ℝ) ^ (j + 1)) =
          Real.coth u - Real.coth (u * (2 : ℝ) ^ N) := by
      intro N
      have hcongr : ∀ j ∈ Finset.range N,
          1 / Real.sinh (u * (2 : ℝ) ^ (j + 1)) =
            Real.coth (u * (2 : ℝ) ^ j) - Real.coth (u * (2 : ℝ) ^ (j + 1)) := fun j _ ↦ by
        have h1 := coth_sub_coth_two_mul (u := u * (2 : ℝ) ^ j) (by positivity)
        rw [show 2 * (u * (2 : ℝ) ^ j) = u * (2 : ℝ) ^ (j + 1) by rw [pow_succ]; ring] at h1
        exact h1.symm
      rw [Finset.sum_congr rfl hcongr,
        Finset.sum_range_sub' (fun j ↦ Real.coth (u * (2 : ℝ) ^ j)) N]
      simp
    simp_rw [hpart]
    have htend : Tendsto (fun N : ℕ ↦ u * (2 : ℝ) ^ N) atTop atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).const_mul_atTop hu
    exact tendsto_const_nhds.sub (Real.tendsto_coth_atTop.comp htend)
  have h := (hasSum_nat_add_iff' (f := fun j : ℕ ↦ 1 / Real.sinh (u * (2 : ℝ) ^ j))
    (g := Real.coth u - 1 + (Real.sinh u)⁻¹) 1).mp
  simp only [Finset.sum_range_one, pow_zero, mul_one] at h
  rw [one_div (Real.sinh u), add_sub_cancel_right] at h
  exact h htail

/-- Section 8.5, `\eqref{H25p1p1}` (`main.tex:1443–1446`, Hansen Eq. (25.1.1)):
$\sum_{j=0}^\infty \mathrm{csch}(2k\pi \cdot 2^j) = \coth(2k\pi) - 1 + \mathrm{csch}(2k\pi)$
for $k \ge 1$. -/
theorem hasSum_inv_sinh_two_mul_pi_two_pow (k : ℕ) :
    HasSum (fun j : ℕ ↦ 1 / Real.sinh (2 * ((k : ℝ) + 1) * π * (2 : ℝ) ^ j))
      (Real.coth (2 * ((k : ℝ) + 1) * π) - 1 + (Real.sinh (2 * ((k : ℝ) + 1) * π))⁻¹) :=
  hasSum_inv_sinh_mul_two_pow (by positivity)

private lemma hasSum_alt_exp_neg_pi_div :
    HasSum (fun k : ℕ ↦ (-1 : ℝ) ^ (k + 1) * Real.exp (-((k : ℝ) + 1) * π) / ((k : ℝ) + 1))
      (-Real.log (1 + Real.exp (-π))) := by
  have hr : |Real.exp (-π)| < 1 := by
    rw [abs_of_pos (Real.exp_pos _)]; exact exp_neg_pi_lt_one
  have h := (hasSum_log_one_add_neg_alt hr).neg
  refine h.congr_fun fun k ↦ ?_
  rw [neg_neg, ← Real.exp_nat_mul]
  have harg : ((k + 1 : ℕ) : ℝ) * (-π) = -((k : ℝ) + 1) * π := by push_cast; ring
  rw [harg]

/-- Section 8.5, `\eqref{Ls3D}` (`main.tex:1450–1453`):
$\sum_{k=1}^\infty \frac{(-1)^k e^{-k\pi} \coth(k\pi)}{k}
  = \ln\left(\frac{(1+e^{-\pi}) e^{\pi/12}}{\sqrt{2}}\right)$. -/
theorem hasSum_alt_exp_mul_coth_div :
    HasSum (fun k : ℕ ↦
      (-1 : ℝ) ^ (k + 1) * Real.exp (-((k : ℝ) + 1) * π) * Real.coth (((k : ℝ) + 1) * π) /
        ((k : ℝ) + 1))
      (Real.log ((1 + Real.exp (-π)) * Real.exp (π / 12) / Real.sqrt 2)) := by
  have hswap := (Equiv.prodComm ℕ ℕ).hasSum_iff.mpr hasSum_exp_neg_pi_div_sinh_two_pow
  have hfib := hswap.prod_fiberwise fun k : ℕ ↦ by
    have hinner := (hasSum_inv_sinh_two_mul_pi_two_pow k).mul_left
      (Real.exp (-((k : ℝ) + 1) * π) * (-1 : ℝ) ^ (k + 1) / ((k : ℝ) + 1))
    refine hinner.congr_fun fun j ↦ ?_
    simp only [Function.comp_def, Equiv.prodComm_apply, Prod.swap]
    rw [div_mul_div_comm, mul_one]
  have hsub : HasSum (fun k : ℕ ↦
      (-1 : ℝ) ^ (k + 1) * Real.exp (-((k : ℝ) + 1) * π) *
        (Real.coth (((k : ℝ) + 1) * π) - 1) / ((k : ℝ) + 1))
      (-2 * Real.log ((2 : ℝ) ^ (1 / 4 : ℝ) * Real.exp (-π / 24) / (1 + Real.exp (-π)))) := by
    refine hfib.congr_fun fun k ↦ ?_
    have hc := coth_two_mul_add_inv_sinh (u := ((k : ℝ) + 1) * π) (by positivity)
    rw [show 2 * (((k : ℝ) + 1) * π) = 2 * ((k : ℝ) + 1) * π by ring] at hc
    rw [show Real.coth (2 * ((k : ℝ) + 1) * π) - 1 + (Real.sinh (2 * ((k : ℝ) + 1) * π))⁻¹ =
      Real.coth (((k : ℝ) + 1) * π) - 1 by linarith]
    ring
  have hadd := hsub.add hasSum_alt_exp_neg_pi_div
  have hrhs : -2 * Real.log ((2 : ℝ) ^ (1 / 4 : ℝ) * Real.exp (-π / 24) / (1 + Real.exp (-π))) +
      -Real.log (1 + Real.exp (-π)) =
      Real.log ((1 + Real.exp (-π)) * Real.exp (π / 12) / Real.sqrt 2) := by
    rw [Real.log_div (by positivity) (by positivity),
      Real.log_mul (by positivity) (Real.exp_pos _).ne',
      Real.log_rpow (by norm_num : (0 : ℝ) < 2), Real.log_exp,
      Real.log_div (by positivity) (Real.sqrt_pos.mpr two_pos).ne',
      Real.log_mul (by positivity) (Real.exp_pos _).ne',
      Real.log_exp, Real.log_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  rw [hrhs] at hadd
  exact hadd.congr_fun fun k ↦ by ring

private lemma exp_neg_two_mul_div_sinh (u : ℝ) (hu : u ≠ 0) :
    Real.exp (-2 * u) / Real.sinh u = Real.exp (-u) * Real.coth u - Real.exp (-u) := by
  have hs : Real.sinh u ≠ 0 := Real.sinh_ne_zero.mpr hu
  have hcs : Real.cosh u - Real.sinh u = Real.exp (-u) := Real.cosh_sub_sinh u
  have he : Real.exp (-2 * u) = Real.exp (-u) * Real.exp (-u) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [Real.coth_def, he, ← hcs]
  field_simp [hs]

/-- Section 8.5, `\eqref{Ls3F}` (`main.tex:1464–1467`):
$\sum_{k=1}^\infty \frac{(-1)^k e^{-2k\pi}}{k \sinh(k\pi)}
  = \ln\left(\frac{(1+e^{-\pi})^2 e^{\pi/12}}{\sqrt{2}}\right)$. -/
theorem hasSum_alt_exp_div_sinh :
    HasSum (fun k : ℕ ↦
      (-1 : ℝ) ^ (k + 1) * Real.exp (-2 * ((k : ℝ) + 1) * π) /
        (((k : ℝ) + 1) * Real.sinh (((k : ℝ) + 1) * π)))
      (Real.log ((1 + Real.exp (-π)) ^ 2 * Real.exp (π / 12) / Real.sqrt 2)) := by
  have h := hasSum_alt_exp_mul_coth_div.sub hasSum_alt_exp_neg_pi_div
  have hrhs : Real.log ((1 + Real.exp (-π)) * Real.exp (π / 12) / Real.sqrt 2) -
      -Real.log (1 + Real.exp (-π)) =
      Real.log ((1 + Real.exp (-π)) ^ 2 * Real.exp (π / 12) / Real.sqrt 2) := by
    rw [sub_neg_eq_add,
      Real.log_div (by positivity) (Real.sqrt_pos.mpr two_pos).ne',
      Real.log_mul (by positivity) (Real.exp_pos _).ne',
      Real.log_div (by positivity) (Real.sqrt_pos.mpr two_pos).ne',
      Real.log_mul (by positivity) (Real.exp_pos _).ne',
      Real.log_pow]
    push_cast; ring
  rw [hrhs] at h
  refine h.congr_fun fun k ↦ ?_
  have he := exp_neg_two_mul_div_sinh (((k : ℝ) + 1) * π) (by positivity)
  rw [show -2 * (((k : ℝ) + 1) * π) = -2 * ((k : ℝ) + 1) * π by ring,
    show -(((k : ℝ) + 1) * π) = -((k : ℝ) + 1) * π by ring] at he
  symm
  calc (-1 : ℝ) ^ (k + 1) * Real.exp (-((k : ℝ) + 1) * π) * Real.coth (((k : ℝ) + 1) * π) /
        ((k : ℝ) + 1) -
        (-1 : ℝ) ^ (k + 1) * Real.exp (-((k : ℝ) + 1) * π) / ((k : ℝ) + 1)
      = ((-1 : ℝ) ^ (k + 1) / ((k : ℝ) + 1)) *
          (Real.exp (-((k : ℝ) + 1) * π) * Real.coth (((k : ℝ) + 1) * π) -
            Real.exp (-((k : ℝ) + 1) * π)) := by ring
    _ = ((-1 : ℝ) ^ (k + 1) / ((k : ℝ) + 1)) *
          (Real.exp (-2 * ((k : ℝ) + 1) * π) / Real.sinh (((k : ℝ) + 1) * π)) := by rw [← he]
    _ = _ := by rw [div_mul_div_comm]

/-- Section 8.5, `\eqref{Ls3E}` (`main.tex:1457–1460`): direct relation between the
`csch` series `\eqref{Ls3F}` and the `coth` series `\eqref{Ls3D}`. -/
theorem tsum_alt_exp_div_sinh_eq :
    (∑' k : ℕ, (-1 : ℝ) ^ (k + 1) * Real.exp (-2 * ((k : ℝ) + 1) * π) /
        (((k : ℝ) + 1) * Real.sinh (((k : ℝ) + 1) * π))) =
      (∑' k : ℕ, (-1 : ℝ) ^ (k + 1) * Real.exp (-((k : ℝ) + 1) * π) *
        Real.coth (((k : ℝ) + 1) * π) / ((k : ℝ) + 1)) + Real.log (1 + Real.exp (-π)) := by
  rw [hasSum_alt_exp_div_sinh.tsum_eq, hasSum_alt_exp_mul_coth_div.tsum_eq,
    Real.log_div (by positivity) (Real.sqrt_pos.mpr two_pos).ne',
    Real.log_mul (by positivity) (Real.exp_pos _).ne',
    Real.log_div (by positivity) (Real.sqrt_pos.mpr two_pos).ne',
    Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_pow]
  push_cast; ring

private lemma summable_two_pow_exp_triple :
    Summable (fun t : (ℕ × ℕ) × ℕ ↦
      (2 : ℝ) ^ t.1.1 *
        Real.exp (-((t.2 : ℝ) + 1) * π * (2 * (((2 * t.1.2 + 1) * 2 ^ t.1.1 : ℕ) : ℝ) + 1))) := by
  have h2e : 2 * Real.exp (-π) < 1 := by
    have hpi : (1 : ℝ) < π := by linarith [Real.pi_gt_three]
    have he : Real.exp 1 < Real.exp π := Real.exp_lt_exp.mpr hpi
    have h2 : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hgt : (2 : ℝ) < Real.exp π := lt_trans h2 he
    rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos _)]
    exact hgt
  have hbound : Summable (fun t : (ℕ × ℕ) × ℕ ↦
      Real.exp (-π * ((t.2 : ℝ) + 1)) * Real.exp (-π * (2 * (t.1.2 : ℝ) + 1)) *
        ((2 * Real.exp (-π)) ^ t.1.1)) := by
    have hk : Summable (fun k : ℕ ↦ Real.exp (-π * ((k : ℝ) + 1))) := by
      have hg := (summable_geometric_of_lt_one (Real.exp_pos (-π)).le exp_neg_pi_lt_one).mul_left
        (Real.exp (-π))
      refine hg.congr fun k ↦ ?_; rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
    have hn : Summable (fun n : ℕ ↦ Real.exp (-π * (2 * (n : ℝ) + 1))) := by
      have hg := (summable_geometric_of_lt_one (Real.exp_pos (-2 * π)).le
        (Real.exp_lt_one_iff.mpr (by linarith [Real.pi_pos]))).mul_left (Real.exp (-π))
      refine hg.congr fun n ↦ ?_; rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
    have hj : Summable (fun j : ℕ ↦ (2 * Real.exp (-π)) ^ j) :=
      summable_geometric_of_lt_one (by positivity) h2e
    have hjn : Summable (fun p : ℕ × ℕ ↦
        Real.exp (-π * (2 * (p.2 : ℝ) + 1)) * (2 * Real.exp (-π)) ^ p.1) :=
      (hj.mul_of_nonneg hn (fun _ ↦ by positivity) (fun _ ↦ (Real.exp_pos _).le)).congr
        fun p ↦ mul_comm _ _
    exact (hjn.mul_of_nonneg hk (fun _ ↦ by positivity) (fun _ ↦ (Real.exp_pos _).le)).congr
      fun t ↦ by ring
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun ⟨⟨j, n⟩, k⟩ ↦ ?_) hbound
  rw [mul_pow, ← Real.exp_nat_mul]
  have hprod : Real.exp (-π * ((k : ℝ) + 1)) * Real.exp (-π * (2 * (n : ℝ) + 1)) *
      ((2 : ℝ) ^ j * Real.exp ((j : ℝ) * -π)) =
      (2 : ℝ) ^ j * Real.exp (-π * ((k : ℝ) + 1 + (2 * (n : ℝ) + 1) + (j : ℝ))) := by
    rw [← mul_assoc, mul_comm _ ((2 : ℝ) ^ j), mul_assoc, ← Real.exp_add, ← Real.exp_add]
    congr 2; ring
  rw [hprod]
  apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (by positivity)
  push_cast
  have h1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith
  have h2 : (1 : ℝ) ≤ 2 * (n : ℝ) + 1 := by linarith
  have h3 : (1 : ℝ) ≤ (2 : ℝ) ^ j := by exact_mod_cast Nat.one_le_two_pow
  have h4 : (j : ℝ) ≤ (2 : ℝ) ^ j := by exact_mod_cast (Nat.lt_two_pow_self (n := j)).le
  have hmul : (2 * (n : ℝ) + 1) + (2 : ℝ) ^ j ≤ 2 * ((2 * (n : ℝ) + 1) * (2 : ℝ) ^ j) := by
    nlinarith
  have hprod2 : (2 * (n : ℝ) + 1) + (2 : ℝ) ^ j ≤
      ((k : ℝ) + 1) * (2 * ((2 * (n : ℝ) + 1) * (2 : ℝ) ^ j)) := by nlinarith
  nlinarith [Real.pi_pos]

private lemma hasSum_exp_odd_sub_even (u : ℝ) (hu : 0 < u) :
    HasSum (fun n : ℕ ↦ -Real.exp (-u * (2 * (n : ℝ) + 1)) + Real.exp (-u * (2 * (n : ℝ) + 2)))
      (-Real.exp (-u / 2) / (2 * Real.cosh (u / 2))) := by
  have hlt : Real.exp (-2 * u) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hg := (hasSum_geometric_of_lt_one (Real.exp_pos _).le hlt).mul_left
    (-Real.exp (-u) + Real.exp (-2 * u))
  have hval : (-Real.exp (-u) + Real.exp (-2 * u)) * (1 - Real.exp (-2 * u))⁻¹ =
      -Real.exp (-u / 2) / (2 * Real.cosh (u / 2)) := by
    rw [Real.cosh_eq]
    set s : ℝ := Real.exp (-u / 2)
    set t : ℝ := Real.exp (u / 2)
    have hs4 : Real.exp (-2 * u) = s ^ 4 := by
      simp only [s, ← Real.exp_nat_mul]; congr 1; ring
    have hs2 : Real.exp (-u) = s ^ 2 := by
      simp only [s, ← Real.exp_nat_mul]; congr 1; ring
    have hsn : Real.exp (-(u / 2)) = s := by simp only [s]; congr 1; ring
    have hst : s * t = 1 := by
      simp only [s, t, ← Real.exp_add, show -u / 2 + u / 2 = 0 by ring, Real.exp_zero]
    have hne : 1 - s ^ 4 ≠ 0 := by rw [← hs4]; linarith
    have hc : t + s ≠ 0 := by positivity
    rw [hs4, hs2, hsn]
    field_simp [hc, hne]
    linear_combination -s * (1 - s ^ 2) * hst
  rw [hval] at hg
  refine hg.congr_fun fun n ↦ ?_
  have h1 : Real.exp (-u) * Real.exp (-2 * u) ^ n = Real.exp (-u * (2 * (n : ℝ) + 1)) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
  have h2 : Real.exp (-2 * u) * Real.exp (-2 * u) ^ n = Real.exp (-u * (2 * (n : ℝ) + 2)) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
  linear_combination h1 - h2

private lemma summable_qTwo_triple_term :
    Summable (fun t : (ℕ × ℕ) × ℕ ↦
      (2 : ℝ) ^ t.1.1 * ((-1 : ℝ) ^ (t.2 + 1) / ((t.2 : ℝ) + 1)) *
        (-Real.exp (-((t.2 : ℝ) + 1) * (2 * (2 * ((t.1.2 : ℝ) + 1) - 1) * (2 : ℝ) ^ t.1.1 + 1) * π)
          + Real.exp (-((t.2 : ℝ) + 1) * (4 * ((t.1.2 : ℝ) + 1) * (2 : ℝ) ^ t.1.1 + 1) * π))) := by
  refine Summable.of_norm_bounded (summable_two_pow_exp_triple.mul_left 2) fun ⟨⟨j, n⟩, k⟩ ↦ ?_
  dsimp only
  simp only [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow,
    abs_of_pos (by positivity : (0 : ℝ) < 2),
    abs_of_pos (by positivity : (0 : ℝ) < (k : ℝ) + 1)]
  have he1 : -((k : ℝ) + 1) * (2 * (2 * ((n : ℝ) + 1) - 1) * (2 : ℝ) ^ j + 1) * π =
      -((k : ℝ) + 1) * π * (2 * (((2 * n + 1) * 2 ^ j : ℕ) : ℝ) + 1) := by push_cast; ring
  have he2 : -((k : ℝ) + 1) * (4 * ((n : ℝ) + 1) * (2 : ℝ) ^ j + 1) * π ≤
      -((k : ℝ) + 1) * π * (2 * (((2 * n + 1) * 2 ^ j : ℕ) : ℝ) + 1) := by
    push_cast
    have hpos : (0 : ℝ) < ((k : ℝ) + 1) * π * (2 : ℝ) ^ j := by positivity
    nlinarith
  have habs : |-Real.exp (-((k : ℝ) + 1) * (2 * (2 * ((n : ℝ) + 1) - 1) * (2 : ℝ) ^ j + 1) * π) +
      Real.exp (-((k : ℝ) + 1) * (4 * ((n : ℝ) + 1) * (2 : ℝ) ^ j + 1) * π)| ≤
      2 * Real.exp (-((k : ℝ) + 1) * π * (2 * (((2 * n + 1) * 2 ^ j : ℕ) : ℝ) + 1)) := by
    calc |-Real.exp (-((k : ℝ) + 1) * (2 * (2 * ((n : ℝ) + 1) - 1) * (2 : ℝ) ^ j + 1) * π) +
            Real.exp (-((k : ℝ) + 1) * (4 * ((n : ℝ) + 1) * (2 : ℝ) ^ j + 1) * π)|
        ≤ |-Real.exp (-((k : ℝ) + 1) * (2 * (2 * ((n : ℝ) + 1) - 1) * (2 : ℝ) ^ j + 1) * π)| +
            |Real.exp (-((k : ℝ) + 1) * (4 * ((n : ℝ) + 1) * (2 : ℝ) ^ j + 1) * π)| :=
          abs_add_le _ _
      _ = Real.exp (-((k : ℝ) + 1) * π * (2 * (((2 * n + 1) * 2 ^ j : ℕ) : ℝ) + 1)) +
            Real.exp (-((k : ℝ) + 1) * (4 * ((n : ℝ) + 1) * (2 : ℝ) ^ j + 1) * π) := by
          rw [abs_neg, abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _), he1]
      _ ≤ _ := by linarith [Real.exp_le_exp.mpr he2]
  have hle : (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
  have hmul : (2 : ℝ) ^ j * (1 / ((k : ℝ) + 1)) ≤ (2 : ℝ) ^ j := by
    nlinarith [show (0 : ℝ) < (2 : ℝ) ^ j by positivity]
  calc (2 : ℝ) ^ j * (1 / ((k : ℝ) + 1)) *
        |-Real.exp (-((k : ℝ) + 1) * (2 * (2 * ((n : ℝ) + 1) - 1) * (2 : ℝ) ^ j + 1) * π) +
          Real.exp (-((k : ℝ) + 1) * (4 * ((n : ℝ) + 1) * (2 : ℝ) ^ j + 1) * π)|
      ≤ (2 : ℝ) ^ j * (2 * Real.exp (-((k : ℝ) + 1) * π *
          (2 * (((2 * n + 1) * 2 ^ j : ℕ) : ℝ) + 1))) :=
        mul_le_mul hmul habs (abs_nonneg _) (by positivity)
    _ = _ := by ring

private lemma hasSum_qTwo_triple_joint :
    HasSum (fun t : (ℕ × ℕ) × ℕ ↦
      (2 : ℝ) ^ t.1.1 * ((-1 : ℝ) ^ (t.2 + 1) / ((t.2 : ℝ) + 1)) *
        (-Real.exp (-((t.2 : ℝ) + 1) * (2 * (2 * ((t.1.2 : ℝ) + 1) - 1) * (2 : ℝ) ^ t.1.1 + 1) * π)
          + Real.exp (-((t.2 : ℝ) + 1) * (4 * ((t.1.2 : ℝ) + 1) * (2 : ℝ) ^ t.1.1 + 1) * π)))
      (Real.log ((2 : ℝ) ^ (1 / 4 : ℝ) * Real.exp (-π / 24) / (1 + Real.exp (-π)))) := by
  set P : ℝ := (2 : ℝ) ^ (1 / 4 : ℝ) * Real.exp (-π / 24) / (1 + Real.exp (-π))
  have hP : 0 < P := by positivity
  have hlog : HasSum (fun m : ℕ ↦ Real.log (1 + Real.exp (-π * (2 * ((m : ℝ) + 1) + 1))))
      (Real.log P) := by
    have hcont := (Real.continuousAt_log hP.ne').tendsto.comp hasProd_one_add_exp_neg_pi_odd
    refine hcont.congr fun s ↦ ?_
    dsimp only [Function.comp_def]
    rw [Real.log_prod fun m _ ↦ by positivity]
  have hfib := summable_qTwo_triple_term.hasSum.prod_fiberwise fun p : ℕ × ℕ ↦ by
    have hr1 : |Real.exp (-π * (2 * (((2 * p.2 + 1) * 2 ^ p.1 : ℕ) : ℝ) + 1))| < 1 := by
      rw [abs_of_pos (Real.exp_pos _), Real.exp_lt_one_iff]
      nlinarith [Real.pi_pos, show (0 : ℝ) < 2 * (((2 * p.2 + 1) * 2 ^ p.1 : ℕ) : ℝ) + 1 by
        positivity]
    have hr2 : |Real.exp (-π * (2 * (((2 * p.2 + 2) * 2 ^ p.1 : ℕ) : ℝ) + 1))| < 1 := by
      rw [abs_of_pos (Real.exp_pos _), Real.exp_lt_one_iff]
      nlinarith [Real.pi_pos, show (0 : ℝ) < 2 * (((2 * p.2 + 2) * 2 ^ p.1 : ℕ) : ℝ) + 1 by
        positivity]
    have hdiff := ((hasSum_log_one_add_neg_alt hr1).sub (hasSum_log_one_add_neg_alt hr2)).mul_left
      ((2 : ℝ) ^ p.1)
    refine hdiff.congr_fun fun k ↦ ?_
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
    have ha1 : ((k + 1 : ℕ) : ℝ) * (-π * (2 * (((2 * p.2 + 1) * 2 ^ p.1 : ℕ) : ℝ) + 1)) =
        -((k : ℝ) + 1) * (2 * (2 * ((p.2 : ℝ) + 1) - 1) * (2 : ℝ) ^ p.1 + 1) * π := by
      push_cast; ring
    have ha2 : ((k + 1 : ℕ) : ℝ) * (-π * (2 * (((2 * p.2 + 2) * 2 ^ p.1 : ℕ) : ℝ) + 1)) =
        -((k : ℝ) + 1) * (4 * ((p.2 : ℝ) + 1) * (2 : ℝ) ^ p.1 + 1) * π := by
      push_cast; ring
    rw [ha1, ha2]; ring
  have hT : HasSum (fun p : ℕ × ℕ ↦ (2 : ℝ) ^ p.1 *
      (Real.log (1 + Real.exp (-π * (2 * (((2 * p.2 + 1) * 2 ^ p.1 : ℕ) : ℝ) + 1))) -
        ((2 : ℝ) - 1) *
          Real.log (1 + Real.exp (-π * (2 * (((2 * p.2 + 2) * 2 ^ p.1 : ℕ) : ℝ) + 1)))))
      (∑' t : (ℕ × ℕ) × ℕ, (2 : ℝ) ^ t.1.1 * ((-1 : ℝ) ^ (t.2 + 1) / ((t.2 : ℝ) + 1)) *
        (-Real.exp (-((t.2 : ℝ) + 1) * (2 * (2 * ((t.1.2 : ℝ) + 1) - 1) * (2 : ℝ) ^ t.1.1 + 1) * π)
          + Real.exp (-((t.2 : ℝ) + 1) * (4 * ((t.1.2 : ℝ) + 1) * (2 : ℝ) ^ t.1.1 + 1) * π))) := by
    simpa only [show (2 : ℝ) - 1 = 1 by norm_num, one_mul] using hfib
  have heq := prop2_1_series (2 : ℝ) (fun m : ℕ ↦ Real.log (1 + Real.exp (-π * (2 * (m : ℝ) + 1))))
    (hlog.congr_fun fun m ↦ by push_cast; rfl) hT
  exact heq ▸ summable_qTwo_triple_term.hasSum

/-- Section 8.5, `\eqref{H1Lb}` (`main.tex:1474–1477`): iterated triple sum from setting
`q = 2` in `\eqref{q-caseLn}` for `a(m) = 1 + e^{-\pi(2m+1)}`. -/
theorem hasSum_exp_qTwo_triple :
    HasSum (fun j : ℕ ↦ (2 : ℝ) ^ j *
      ∑' k : ℕ, ((-1 : ℝ) ^ (k + 1) / ((k : ℝ) + 1)) *
        ∑' n : ℕ,
          (-Real.exp (-((k : ℝ) + 1) * (2 * (2 * ((n : ℝ) + 1) - 1) * (2 : ℝ) ^ j + 1) * π) +
            Real.exp (-((k : ℝ) + 1) * (4 * ((n : ℝ) + 1) * (2 : ℝ) ^ j + 1) * π)))
      (Real.log ((2 : ℝ) ^ (1 / 4 : ℝ) * Real.exp (-π / 24) / (1 + Real.exp (-π)))) := by
  let e : (ℕ × ℕ) × ℕ ≃ ℕ × (ℕ × ℕ) :=
    ⟨fun x ↦ (x.1.1, (x.2, x.1.2)), fun x ↦ ((x.1, x.2.2), x.2.1),
      fun ⟨⟨_, _⟩, _⟩ ↦ rfl, fun ⟨_, ⟨_, _⟩⟩ ↦ rfl⟩
  have h1 : HasSum (fun x : ℕ × (ℕ × ℕ) ↦
      (2 : ℝ) ^ x.1 * ((-1 : ℝ) ^ (x.2.1 + 1) / ((x.2.1 : ℝ) + 1)) *
        (-Real.exp (-((x.2.1 : ℝ) + 1) * (2 * (2 * ((x.2.2 : ℝ) + 1) - 1) * (2 : ℝ) ^ x.1 + 1) * π)
          + Real.exp (-((x.2.1 : ℝ) + 1) * (4 * ((x.2.2 : ℝ) + 1) * (2 : ℝ) ^ x.1 + 1) * π)))
      (Real.log ((2 : ℝ) ^ (1 / 4 : ℝ) * Real.exp (-π / 24) / (1 + Real.exp (-π)))) :=
    (e.symm.hasSum_iff).mpr hasSum_qTwo_triple_joint
  refine h1.prod_fiberwise fun j ↦ ?_
  have hsj := h1.summable.prod_factor j
  have hfib := hsj.hasSum.prod_fiberwise fun k ↦ (hsj.prod_factor k).hasSum
  have hrw : (∑' b : ℕ × ℕ, (2 : ℝ) ^ (j, b).1 * ((-1 : ℝ) ^ ((j, b).2.1 + 1) / ((j, b).2.1 + 1)) *
      (-Real.exp (-((j, b).2.1 + 1) * (2 * (2 * ((j, b).2.2 + 1) - 1) * (2 : ℝ) ^ (j, b).1 + 1) * π)
        + Real.exp (-((j, b).2.1 + 1) * (4 * ((j, b).2.2 + 1) * (2 : ℝ) ^ (j, b).1 + 1) * π))) =
      (2 : ℝ) ^ j * ∑' k : ℕ, ((-1 : ℝ) ^ (k + 1) / ((k : ℝ) + 1)) *
        ∑' n : ℕ,
          (-Real.exp (-((k : ℝ) + 1) * (2 * (2 * ((n : ℝ) + 1) - 1) * (2 : ℝ) ^ j + 1) * π) +
            Real.exp (-((k : ℝ) + 1) * (4 * ((n : ℝ) + 1) * (2 : ℝ) ^ j + 1) * π)) := by
    rw [← hfib.tsum_eq, ← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    dsimp only
    rw [← tsum_mul_left, ← tsum_mul_left]
    refine tsum_congr fun n ↦ by ring
  exact hrw ▸ hsj.hasSum

/-- Section 8.5, `\eqref{H1Ld}` (`main.tex:1481–1484`): transposed double sum identity
obtained from `\eqref{H1Lb}` by summing over $n$ in terms of $\cosh$. -/
theorem hasSum_alt_div_tsum_two_pow_exp_div_cosh :
    HasSum (fun k : ℕ ↦ ((-1 : ℝ) ^ (k + 1) / ((k : ℝ) + 1)) *
      ∑' j : ℕ, (2 : ℝ) ^ j * Real.exp (-((k : ℝ) + 1) * π * ((2 : ℝ) ^ j + 1)) /
        Real.cosh (((k : ℝ) + 1) * π * (2 : ℝ) ^ j))
      (Real.log ((1 + Real.exp (-π)) ^ 2 * Real.exp (π / 12) / Real.sqrt 2)) := by
  let e : (ℕ × ℕ) × ℕ ≃ (ℕ × ℕ) × ℕ :=
    ⟨fun x ↦ ((x.2, x.1.1), x.1.2), fun x ↦ ((x.1.2, x.2), x.1.1),
      fun ⟨⟨_, _⟩, _⟩ ↦ rfl, fun ⟨⟨_, _⟩, _⟩ ↦ rfl⟩
  have h1 := ((e.symm.hasSum_iff).mpr hasSum_qTwo_triple_joint).mul_left (-2 : ℝ)
  have hrhs : -2 * Real.log ((2 : ℝ) ^ (1 / 4 : ℝ) * Real.exp (-π / 24) / (1 + Real.exp (-π))) =
      Real.log ((1 + Real.exp (-π)) ^ 2 * Real.exp (π / 12) / Real.sqrt 2) := by
    rw [Real.log_div (by positivity) (by positivity),
      Real.log_mul (by positivity) (Real.exp_pos _).ne',
      Real.log_rpow (by norm_num : (0 : ℝ) < 2), Real.log_exp,
      Real.log_div (by positivity) (Real.sqrt_pos.mpr two_pos).ne',
      Real.log_mul (by positivity) (Real.exp_pos _).ne',
      Real.log_pow, Real.log_exp, Real.log_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    push_cast; ring
  rw [hrhs] at h1
  have hkj : HasSum (fun p : ℕ × ℕ ↦
      ((-1 : ℝ) ^ (p.1 + 1) / ((p.1 : ℝ) + 1)) *
        ((2 : ℝ) ^ p.2 * Real.exp (-((p.1 : ℝ) + 1) * π * ((2 : ℝ) ^ p.2 + 1)) /
          Real.cosh (((p.1 : ℝ) + 1) * π * (2 : ℝ) ^ p.2)))
      (Real.log ((1 + Real.exp (-π)) ^ 2 * Real.exp (π / 12) / Real.sqrt 2)) := by
    refine h1.prod_fiberwise fun ⟨k, j⟩ ↦ ?_
    have hu : 0 < 2 * ((k : ℝ) + 1) * π * (2 : ℝ) ^ j := by positivity
    have hinner := (hasSum_exp_odd_sub_even _ hu).mul_left
      ((-2 : ℝ) * (2 : ℝ) ^ j * ((-1 : ℝ) ^ (k + 1) / ((k : ℝ) + 1)) *
        Real.exp (-((k : ℝ) + 1) * π))
    have hval : (-2 : ℝ) * (2 : ℝ) ^ j * ((-1 : ℝ) ^ (k + 1) / ((k : ℝ) + 1)) *
        Real.exp (-((k : ℝ) + 1) * π) *
        (-Real.exp (-(2 * ((k : ℝ) + 1) * π * (2 : ℝ) ^ j) / 2) /
          (2 * Real.cosh (2 * ((k : ℝ) + 1) * π * (2 : ℝ) ^ j / 2))) =
        ((-1 : ℝ) ^ (k + 1) / ((k : ℝ) + 1)) *
          ((2 : ℝ) ^ j * Real.exp (-((k : ℝ) + 1) * π * ((2 : ℝ) ^ j + 1)) /
            Real.cosh (((k : ℝ) + 1) * π * (2 : ℝ) ^ j)) := by
      rw [show 2 * ((k : ℝ) + 1) * π * (2 : ℝ) ^ j / 2 = ((k : ℝ) + 1) * π * (2 : ℝ) ^ j by ring,
        show -(2 * ((k : ℝ) + 1) * π * (2 : ℝ) ^ j) / 2 =
          -(((k : ℝ) + 1) * π * (2 : ℝ) ^ j) by ring]
      have he : Real.exp (-((k : ℝ) + 1) * π) * Real.exp (-(((k : ℝ) + 1) * π * (2 : ℝ) ^ j)) =
          Real.exp (-((k : ℝ) + 1) * π * ((2 : ℝ) ^ j + 1)) := by
        rw [← Real.exp_add]; congr 1; ring
      have hc : Real.cosh (((k : ℝ) + 1) * π * (2 : ℝ) ^ j) ≠ 0 := (Real.cosh_pos _).ne'
      have hk : ((k : ℝ) + 1) ≠ 0 := by positivity
      calc (-2 : ℝ) * (2 : ℝ) ^ j * ((-1 : ℝ) ^ (k + 1) / ((k : ℝ) + 1)) *
            Real.exp (-((k : ℝ) + 1) * π) *
            (-Real.exp (-(((k : ℝ) + 1) * π * (2 : ℝ) ^ j)) /
              (2 * Real.cosh (((k : ℝ) + 1) * π * (2 : ℝ) ^ j)))
          = ((-1 : ℝ) ^ (k + 1) / ((k : ℝ) + 1)) *
              ((2 : ℝ) ^ j *
                (Real.exp (-((k : ℝ) + 1) * π) * Real.exp (-(((k : ℝ) + 1) * π * (2 : ℝ) ^ j))) /
                Real.cosh (((k : ℝ) + 1) * π * (2 : ℝ) ^ j)) := by
            field_simp [hc, hk]
        _ = _ := by rw [he]
    rw [hval] at hinner
    refine hinner.congr_fun fun n ↦ ?_
    simp only [Function.comp_def, e, Equiv.coe_fn_symm_mk]
    have ha1 : Real.exp (-((k : ℝ) + 1) * π) *
        Real.exp (-(2 * ((k : ℝ) + 1) * π * (2 : ℝ) ^ j) * (2 * (n : ℝ) + 1)) =
        Real.exp (-((k : ℝ) + 1) * (2 * (2 * ((n : ℝ) + 1) - 1) * (2 : ℝ) ^ j + 1) * π) := by
      rw [← Real.exp_add]; congr 1; ring
    have ha2 : Real.exp (-((k : ℝ) + 1) * π) *
        Real.exp (-(2 * ((k : ℝ) + 1) * π * (2 : ℝ) ^ j) * (2 * (n : ℝ) + 2)) =
        Real.exp (-((k : ℝ) + 1) * (4 * ((n : ℝ) + 1) * (2 : ℝ) ^ j + 1) * π) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [← ha1, ← ha2]; ring
  refine hkj.prod_fiberwise fun k ↦ ?_
  have hs := hkj.summable.prod_factor k
  rw [← tsum_mul_left]
  exact hs.hasSum

/-- Appendix A, `\eqref{AltEq}` (`main.tex:1730–1746`, complex form):
for $q \in \mathbb{C}$ with $\lVert q \rVert > 1$,
$\sum_{j=0}^\infty \frac{2^{j+1}}{q^{2^{j+1}} + 1} = \frac{2}{q^2 - 1}$,
proved from Teixeira's identity (`hasSum_teixeira`) via $q \mapsto q^{-1}$. -/
theorem hasSum_two_pow_succ_div_pow_add_one {q : ℂ} (hq : 1 < ‖q‖) :
    HasSum (fun j : ℕ ↦ (2 : ℂ) ^ (j + 1) / (q ^ (2 ^ (j + 1)) + 1)) (2 / (q ^ 2 - 1)) := by
  have hq0 : q ≠ 0 := by intro h; simp [h] at hq; linarith
  have hqinv : ‖q⁻¹‖ < 1 := by
    rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hq
  have hteix := hasSum_teixeira hqinv
  have h1 : HasSum (fun j : ℕ ↦ (2 : ℂ) ^ j / (q ^ (2 ^ j) + 1)) (1 / (q - 1)) := by
    have hrhs : q⁻¹ / (1 - q⁻¹) = 1 / (q - 1) := by
      have hq1 : q - 1 ≠ 0 := by
        intro h
        have h1' : q = 1 := sub_eq_zero.mp h
        rw [h1', norm_one] at hq
        exact lt_irrefl 1 hq
      have hqi : 1 - q⁻¹ ≠ 0 := by
        intro h; have : q⁻¹ = 1 := (sub_eq_zero.mp h).symm; rw [this, norm_one] at hqinv
        exact lt_irrefl 1 hqinv
      field_simp [hq0, hq1, hqi]
    rw [hrhs] at hteix
    refine hteix.congr_fun fun j ↦ ?_
    have hp0 : q ^ (2 ^ j) ≠ 0 := pow_ne_zero _ hq0
    have hnorm : 1 < ‖q ^ (2 ^ j)‖ := by
      rw [norm_pow]; exact one_lt_pow₀ hq (Nat.pow_pos two_pos).ne'
    have hadd1 : q ^ (2 ^ j) + 1 ≠ 0 := by
      intro h; have h' : q ^ (2 ^ j) = -1 := eq_neg_of_add_eq_zero_left h
      rw [h', norm_neg, norm_one] at hnorm; exact lt_irrefl 1 hnorm
    have hadd2 : 1 + (q⁻¹) ^ (2 ^ j) ≠ 0 := by
      rw [inv_pow]; intro h
      have : q ^ (2 ^ j) * (1 + (q ^ (2 ^ j))⁻¹) = 0 := by rw [h, mul_zero]
      rw [mul_add, mul_one, mul_inv_cancel₀ hp0] at this
      exact hadd1 this
    rw [inv_pow]; field_simp [hp0, hadd1, hadd2]
  have hshift := (hasSum_nat_add_iff' (f := fun j : ℕ ↦ (2 : ℂ) ^ j / (q ^ (2 ^ j) + 1))
    (g := 1 / (q - 1)) 1).mpr h1
  simp only [Finset.sum_range_one, pow_zero, pow_one] at hshift
  have hdiff : 1 / (q - 1) - 1 / (q + 1) = 2 / (q ^ 2 - 1) := by
    have hq1 : q - 1 ≠ 0 := by
      intro h; have : q = 1 := sub_eq_zero.mp h; rw [this, norm_one] at hq; exact lt_irrefl 1 hq
    have hq2 : q + 1 ≠ 0 := by
      intro h; have : q = -1 := eq_neg_of_add_eq_zero_left h
      rw [this, norm_neg, norm_one] at hq; exact lt_irrefl 1 hq
    have hq3 : q ^ 2 - 1 ≠ 0 := by
      rw [show q ^ 2 - 1 = (q - 1) * (q + 1) by ring]; exact mul_ne_zero hq1 hq2
    field_simp [hq1, hq2, hq3]; ring
  rw [hdiff] at hshift
  exact hshift

/-- Appendix A, `\eqref{AltEq}` (`main.tex:1730–1746`, real form):
for $q \in \mathbb{R}$ with $|q| > 1$,
$\sum_{j=0}^\infty \frac{2^{j+1}}{q^{2^{j+1}} + 1} = \frac{2}{q^2 - 1}$. -/
theorem hasSum_two_pow_succ_div_pow_add_one_real {q : ℝ} (hq : 1 < |q|) :
    HasSum (fun j : ℕ ↦ (2 : ℝ) ^ (j + 1) / (q ^ (2 ^ (j + 1)) + 1)) (2 / (q ^ 2 - 1)) := by
  have hqC : 1 < ‖(q : ℂ)‖ := by simpa only [Complex.norm_real, Real.norm_eq_abs] using hq
  have h := Complex.reCLM.hasSum (hasSum_two_pow_succ_div_pow_add_one hqC)
  have hcast : ∀ j : ℕ, (((2 : ℂ) ^ (j + 1) / ((q : ℂ) ^ (2 ^ (j + 1)) + 1))).re =
      (2 : ℝ) ^ (j + 1) / (q ^ (2 ^ (j + 1)) + 1) := fun j ↦ by
    rw [show (2 : ℂ) ^ (j + 1) / ((q : ℂ) ^ (2 ^ (j + 1)) + 1) =
      (((2 : ℝ) ^ (j + 1) / (q ^ (2 ^ (j + 1)) + 1) : ℝ) : ℂ) by push_cast; rfl,
      Complex.ofReal_re]
  have hlim : (((2 : ℂ) / ((q : ℂ) ^ 2 - 1))).re = 2 / (q ^ 2 - 1) := by
    rw [show (2 : ℂ) / ((q : ℂ) ^ 2 - 1) = ((2 / (q ^ 2 - 1) : ℝ) : ℂ) by push_cast; rfl,
      Complex.ofReal_re]
  simpa only [Complex.reCLM_apply, hcast, hlim] using h

/-- General form of `\eqref{Cj}` (`main.tex:1488–1491`, Appendix A `main.tex:1718–1746`):
for any $u > 0$,
$\sum_{j=0}^\infty \frac{2^j e^{-u(2^j+1)}}{\cosh(u \cdot 2^j)} = \frac{e^{-2u}}{\sinh u}$. -/
theorem hasSum_two_pow_mul_exp_div_cosh {u : ℝ} (hu : 0 < u) :
    HasSum (fun j : ℕ ↦ (2 : ℝ) ^ j * Real.exp (-u * ((2 : ℝ) ^ j + 1)) /
        Real.cosh (u * (2 : ℝ) ^ j))
      (Real.exp (-2 * u) / Real.sinh u) := by
  have hq : 1 < |Real.exp u| := by
    rw [abs_of_pos (Real.exp_pos u)]; exact Real.one_lt_exp_iff.mpr hu
  have h := (hasSum_two_pow_succ_div_pow_add_one_real hq).mul_left (Real.exp (-u))
  have hrhs : Real.exp (-u) * (2 / (Real.exp u ^ 2 - 1)) = Real.exp (-2 * u) / Real.sinh u := by
    rw [Real.sinh_eq]
    set e : ℝ := Real.exp u
    set ei : ℝ := Real.exp (-u)
    have hs : e - ei ≠ 0 := by
      have : ei < e := Real.exp_lt_exp.mpr (by linarith)
      linarith
    have h2 : e ^ 2 - 1 ≠ 0 := by
      have : (1 : ℝ) < e := Real.one_lt_exp_iff.mpr hu
      nlinarith
    have he0 : ei * e = 1 := by
      simp only [e, ei, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have he1 : Real.exp (-2 * u) = ei ^ 2 := by
      simp only [ei, sq, ← Real.exp_add]; congr 1; ring
    rw [he1]
    field_simp [hs, h2]
    linear_combination -ei * e * he0
  rw [hrhs] at h
  refine h.congr_fun fun j ↦ ?_
  rw [Real.cosh_eq, ← Real.exp_nat_mul]
  set a : ℝ := Real.exp (u * (2 : ℝ) ^ j)
  set ai : ℝ := Real.exp (-(u * (2 : ℝ) ^ j))
  have hc : a + ai ≠ 0 := by positivity
  have he1 : Real.exp (-u * ((2 : ℝ) ^ j + 1)) = Real.exp (-u) * ai := by
    simp only [ai, ← Real.exp_add]; congr 1; ring
  have h1 : Real.exp ((2 ^ (j + 1) : ℕ) * u) = a ^ 2 := by
    simp only [a, sq, ← Real.exp_add]; congr 1; push_cast; rw [pow_succ]; ring
  have h2 : ai * a = 1 := by
    simp only [a, ai, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hd' : a ^ 2 + 1 ≠ 0 := by positivity
  rw [he1, h1]
  field_simp [hc, hd']
  rw [pow_succ]
  linear_combination 2 * (2 : ℝ) ^ j * a * h2

/-- Section 8.5, `\eqref{Cj}` (`main.tex:1488–1491`, Appendix A `main.tex:1718`):
for every $k \ge 1$,
$\sum_{j=0}^\infty \frac{2^j e^{-k\pi(2^j+1)}}{\cosh(k\pi 2^j)}
  = \frac{e^{-2k\pi}}{\sinh(k\pi)}$. -/
theorem hasSum_two_pow_mul_exp_pi_div_cosh (k : ℕ) :
    HasSum (fun j : ℕ ↦ (2 : ℝ) ^ j * Real.exp (-((k : ℝ) + 1) * π * ((2 : ℝ) ^ j + 1)) /
        Real.cosh (((k : ℝ) + 1) * π * (2 : ℝ) ^ j))
      (Real.exp (-2 * ((k : ℝ) + 1) * π) / Real.sinh (((k : ℝ) + 1) * π)) := by
  have h := hasSum_two_pow_mul_exp_div_cosh (u := ((k : ℝ) + 1) * π) (by positivity)
  simpa only [show -2 * (((k : ℝ) + 1) * π) = -2 * ((k : ℝ) + 1) * π by ring,
    show -(((k : ℝ) + 1) * π) * ((2 : ℝ) ^ _ + 1) =
      -((k : ℝ) + 1) * π * ((2 : ℝ) ^ _ + 1) by ring] using h

end InfiniteProductStudy

end Papers.arxiv_2305_17585
