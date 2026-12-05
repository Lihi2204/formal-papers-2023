module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yue Xu, Xiuwu Zhu, "Error term in the
   Cohen-Lenstra heuristic via random matrix approach", arXiv:2308.02232,
   https://arxiv.org/abs/2308.02232. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Papers.arxiv_2308_02232.FiniteFieldCorank
public import Papers.arxiv_2308_02232.QSeriesHelpers
public import Papers.arxiv_2308_02232.SpecialCorank
public import Papers.arxiv_2308_02232.SpectralMarkov
public import Papers.arxiv_2308_02232.WeightedL2
public import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Columns

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
import Papers.arxiv_2308_02232.UniformAsymptotics
import TauCeti.Analysis.Normed.Operator.Compact.Spectrum

/-!
# Hermitian Random Matrix Markov Chain, Spectrum, and Convergence Rate

This module formalizes Section 4.5 (Hermitian case) and Part (3) of the Section 1.3 spectral
theorem of Xu and Zhu (*Error term in the Cohen-Lenstra heuristic via random matrix approach*,
`arXiv:2308.02232`) under standard Lean axioms.

## Main declarations

* **Markov properties and operator**: `transHer_isAperiodicDiag`, `transHer_isMarkovMatrix`,
  `transHer_succ_left_pos`, `transHer_succ_right_pos`, `transHer_isIrreducible`,
  `transHer_isReversible`, and `herOp` on `WeightedL2 (piHer_pos hq)`.
* **Scaling vectors and parity-decoupled eigenvectors**: `summable_pow_sq_mul_piHer`,
  `herScaleVec`, `linearIndependent_herScaleVec`, `herEigenCoeff`, `herEigenvector`,
  `herEigenvector_ne_zero`, `herOp_apply_eigenvector`, `hasEigenvector_herEigenvector`, and
  `span_herEigenvector_eq_span_herScaleVec`.
* **Spectral completeness and `thm_her_spec`**: `eq_zero_of_her_eigenvector_apply_zero`,
  `finrank_eigenspace_herOp_le_one`, `eigenspace_herOp_eq_span`,
  `delta_zero_mem_closure_span_herScaleVec`, `delta_mem_closure_span_herScaleVec`,
  `span_herScaleVec_topologicalClosure`, `herEigenbasis`, `isHilbertSchmidtOp_herOp`,
  `isHilbertSchmidtMarkov_transHer`, `herOp_hilbertSchmidtNorm_sq_eq`, `herOp_isCompactOperator`,
  `hasEigenvalue_herOp_iff`, `pointSpectrum_herOp_eq`, and `thm_her_spec`.
* **Moments, dominant eigenvector, TV norm, and `cor_her_converg`**: `herMoment`, `herMoment_zero`,
  `herMoment_two`, `herLeadVec`, `herSecondVec`, `norm_sq_herLeadVec`, `tvNorm_herLeadVec`,
  `proj_delta_zero_her`, `tvNorm_proj_delta_zero_her`, `her_tv_convergence_le`,
  `her_tv_convergence_lt`, `cor_her_converg_le`, `cor_her_converg`,
  `cor_her_converg_of_quadExt_le`, and `cor_her_converg_of_quadExt`.

## Source correspondence

* `Error_term.tex`:
  - Section 1.3 (line 352) and Section 4.5 (lines 1188--1250): `herOp`, `herEigenvector`,
    `herEigenbasis`, `isHilbertSchmidtOp_herOp`, `herOp_isCompactOperator`, `thm_her_spec`.
  - Section 4.5 (`\label{cor:her_converg}`, lines 1252--1279): `herMoment_two`, `herLeadVec`,
    `herSecondVec`, `norm_sq_herLeadVec`, `tvNorm_herLeadVec`, `proj_delta_zero_her`,
    `tvNorm_proj_delta_zero_her`, `her_tv_convergence_lt`, `cor_her_converg`,
    `cor_her_converg_of_quadExt`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2308_02232

open Filter Function Module.End
open scoped BigOperators ComplexConjugate ENNReal InnerProductSpace Topology

noncomputable section

/-! ### Private algebraic and analytic helpers -/

section Helpers

private lemma markovPow_step_pos {I : Type*} {P : I → I → ℝ} (hP : IsMarkovMatrix P)
    {n : ℕ} {i k l : I} (hik : 0 < markovPow P n i k) (hkl : 0 < P k l) :
    0 < markovPow P (n + 1) i l := by
  have hPn := markovPow_isMarkovMatrix hP n
  have hs : Summable fun r ↦ markovPow P n i r * P r l :=
    Summable.of_nonneg_of_le (fun r ↦ mul_nonneg (hPn.nonneg i r) (hP.nonneg r l))
      (fun r ↦ mul_le_of_le_one_right (hPn.nonneg i r) (hP.le_one r l)) (hPn.row_summable i)
  rw [markovPow_succ]
  exact lt_of_lt_of_le (mul_pos hik hkl)
    (hs.le_tsum k fun r _ ↦ mul_nonneg (hPn.nonneg i r) (hP.nonneg r l))

private lemma etaFin_succ_zpow (k : ℕ) (q : ℝ) :
    etaFin (k + 1) q = etaFin k q * (1 - q ^ (-((k + 1 : ℕ) : ℤ))) := by rw [etaFin_succ]; congr 3

private lemma neg_zpow_inj {q : ℝ} (hq : 1 < q) :
    Function.Injective (fun k : ℕ ↦ (((-q : ℝ) ^ (-(k : ℤ)) : ℝ) : ℂ)) := fun a b hab ↦ by
  have hnorm := congrArg norm hab
  simp only [Complex.norm_real, Real.norm_eq_abs, abs_zpow, abs_neg,
    abs_of_pos (zero_lt_one.trans hq)] at hnorm
  have := StrictMono.injective (fun _ _ (h : _ < _) ↦ zpow_lt_zpow_right₀ hq h) hnorm; omega

private lemma neg_zpow_ne_one {q : ℝ} (hq : 1 < q) {k : ℕ} (hk : k ≠ 0) :
    (((-q : ℝ) ^ (-(k : ℤ)) : ℝ) : ℂ) ≠ 1 := fun h ↦
  hk (neg_zpow_inj hq (by simpa only [Nat.cast_zero, neg_zero, zpow_zero, Complex.ofReal_one]))

private lemma two_mul_tri (k : ℕ) : 2 * (k * (k + 1) / 2) = k * (k + 1) :=
  Nat.mul_div_cancel' (Nat.even_mul_succ_self k).two_dvd

private lemma tvNorm_smul_weightedL2 {I : Type*} {π : I → ℝ} (hπ : ∀ i, 0 < π i)
    (c : ℂ) (μ : WeightedL2 hπ) : tvNorm (c • μ) = ‖c‖ * tvNorm μ := by
  rw [show (⇑(c • μ) : I → ℂ) = fun i ↦ c * μ i from funext (WeightedL2.smul_apply c μ)]
  exact tvNorm_smul c (⇑μ)

private lemma sqrt_inv_sub_one_lt_sq {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    Real.sqrt (x⁻¹ - 1) < Real.sqrt (x⁻¹ ^ 2 - 1) := by
  have hinv : 1 < x⁻¹ := one_lt_inv₀ hx0 |>.mpr hx1
  exact Real.sqrt_lt_sqrt (by linarith) (by nlinarith)

private lemma qPochhammerInf_neg_inv_ne_zero {q : ℝ} (hq : 1 < q) :
    TauCeti.qPochhammerInf (-q)⁻¹ (-q)⁻¹ ≠ 0 := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  refine TauCeti.qPochhammerInf_ne_zero
    (by rw [norm_inv, norm_neg, Real.norm_of_nonneg hq0.le]; exact inv_lt_one_of_one_lt₀ hq)
    fun k h ↦ ?_
  have hnorm := congrArg norm h
  rw [norm_mul, norm_pow, norm_inv, norm_neg, Real.norm_of_nonneg hq0.le, norm_one,
    ← pow_succ'] at hnorm
  exact (pow_lt_one₀ (by positivity) (inv_lt_one_of_one_lt₀ hq) (Nat.succ_ne_zero k)).ne hnorm

private lemma hasSum_geom_q_inv_two {q : ℝ} (hq : 1 < q) :
    HasSum (fun k : ℕ ↦ ‖(((-q : ℝ) ^ (-(k : ℤ)) : ℝ) : ℂ)‖ ^ 2) (1 - q ^ (-2 : ℤ))⁻¹ := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hlt : q ^ (-2 : ℤ) < 1 := by
    rw [zpow_neg, show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, zpow_natCast]
    exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ hq two_ne_zero)
  refine (hasSum_geometric_of_lt_one (zpow_nonneg hq0.le _) hlt).congr_fun fun k ↦ ?_
  rw [Complex.norm_real, Real.norm_eq_abs, abs_zpow, abs_neg, abs_of_pos hq0, sq,
    ← zpow_add₀ hq0.ne', ← zpow_natCast (q ^ (-2 : ℤ)) k, ← zpow_mul]; congr 2; omega

private lemma tvNorm_re_of_tsum_zero {f : ℕ → ℝ} (hf : Summable f) (hf0 : ∑' j, f j = 0)
    (heven : ∀ j, 0 ≤ f (2 * j)) (hodd : ∀ j, f (2 * j + 1) ≤ 0) :
    ∑' j, |f j| = 2 * ∑' j, (-f (2 * j + 1)) := by
  have he : Summable fun j ↦ f (2 * j) := hf.comp_injective fun _ _ h ↦ by omega
  have ho : Summable fun j ↦ f (2 * j + 1) := hf.comp_injective fun _ _ h ↦ by omega
  have hsp : (∑' j, f (2 * j)) + (∑' j, f (2 * j + 1)) = 0 :=
    (tsum_even_add_odd he ho).trans hf0
  have ha1 : ∑' j, |f (2 * j)| = ∑' j, f (2 * j) :=
    tsum_congr fun j ↦ abs_of_nonneg (heven j)
  have ha2 : ∑' j, |f (2 * j + 1)| = ∑' j, (-f (2 * j + 1)) :=
    tsum_congr fun j ↦ abs_of_nonpos (hodd j)
  have ha3 : ∑' j, (-f (2 * j + 1)) = -∑' j, f (2 * j + 1) := tsum_neg
  calc ∑' j, |f j|
      = (∑' j, |f (2 * j)|) + (∑' j, |f (2 * j + 1)|) := (tsum_even_add_odd he.abs ho.abs).symm
    _ = (∑' j, f (2 * j)) + ∑' j, (-f (2 * j + 1)) := by rw [ha1, ha2]
    _ = 2 * ∑' j, (-f (2 * j + 1)) := by rw [ha3]; linarith

end Helpers

/-! ### Section 1: Markov Properties of `transHer` and Operator `herOp` -/

section HermitianMarkov

/-- `transHer q` has strictly positive diagonal entries for `1 < q`. -/
theorem transHer_isAperiodicDiag {q : ℝ} (hq : 1 < q) : IsAperiodicDiag (transHer q) :=
  transHer_self_pos hq

/-- For `1 < q`, `transHer q` is a stochastic (Markov) transition matrix. -/
theorem transHer_isMarkovMatrix {q : ℝ} (hq : 1 < q) : IsMarkovMatrix (transHer q) :=
  ⟨transHer_nonneg hq, hasSum_transHer q⟩

/-- Every down-step entry `transHer q (j + 1) j` is strictly positive for `1 < q`. -/
theorem transHer_succ_left_pos {q : ℝ} (hq : 1 < q) (j : ℕ) : 0 < transHer q (j + 1) j := by
  rw [transHer_succ_left, sub_pos,
    show (-2 * ((j + 1 : ℕ) : ℤ)) = -((2 * (j + 1) : ℕ) : ℤ) by push_cast; ring,
    zpow_neg, zpow_natCast]
  exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ hq (by omega))

/-- Every up-step entry `transHer q i (i + 1)` is strictly positive for `1 < q`. -/
theorem transHer_succ_right_pos {q : ℝ} (hq : 1 < q) (i : ℕ) : 0 < transHer q i (i + 1) := by
  rw [transHer_succ_right]; exact zpow_pos (zero_lt_one.trans hq) _

private lemma markovPow_transHer_add_pos {q : ℝ} (hq : 1 < q) :
    ∀ d i : ℕ, 0 < markovPow (transHer q) (d + 1) i (i + d + 1)
  | 0, i => by rw [zero_add, add_zero, markovPow_one]; exact transHer_succ_right_pos hq i
  | d + 1, i => by
    rw [show i + (d + 1) + 1 = (i + d + 1) + 1 by omega]
    exact markovPow_step_pos (transHer_isMarkovMatrix hq)
      (markovPow_transHer_add_pos hq d i) (transHer_succ_right_pos hq (i + d + 1))

private lemma markovPow_transHer_sub_pos {q : ℝ} (hq : 1 < q) :
    ∀ d j : ℕ, 0 < markovPow (transHer q) (d + 1) (j + d + 1) j
  | 0, j => by rw [zero_add, add_zero, markovPow_one]; exact transHer_succ_left_pos hq j
  | d + 1, j => by
    rw [show j + (d + 1) + 1 = (j + 1) + d + 1 by omega]
    exact markovPow_step_pos (transHer_isMarkovMatrix hq)
      (markovPow_transHer_sub_pos hq d (j + 1)) (transHer_succ_left_pos hq j)

/-- For `1 < q`, `transHer q` is irreducible on `ℕ`. -/
theorem transHer_isIrreducible {q : ℝ} (hq : 1 < q) : IsIrreducible (transHer q) := fun i j ↦ by
  rcases lt_trichotomy i j with hij | rfl | hij
  · obtain ⟨d, rfl⟩ : ∃ d, j = i + d + 1 := ⟨j - i - 1, by omega⟩
    exact ⟨d + 1, Nat.succ_pos d, markovPow_transHer_add_pos hq d i⟩
  · exact ⟨1, one_pos, by rw [markovPow_one]; exact transHer_self_pos hq i⟩
  · obtain ⟨d, rfl⟩ : ∃ d, i = j + d + 1 := ⟨i - j - 1, by omega⟩
    exact ⟨d + 1, Nat.succ_pos d, markovPow_transHer_sub_pos hq d j⟩

private lemma piHer_succ_balance {q : ℝ} (hq : 1 < q) (i : ℕ) :
    piHer q i * transHer q i (i + 1) = piHer q (i + 1) * transHer q (i + 1) i := by
  have hq0 : 0 < q := zero_lt_one.trans hq; have hq2 : 1 < q ^ 2 := one_lt_pow₀ hq two_ne_zero
  rw [piHer_def, piHer_def, transHer_succ_right, transHer_succ_left]
  have hpow : q ^ ((i + 1) ^ 2) = q ^ (i ^ 2) * (q ^ (-2 * (i : ℤ) - 1))⁻¹ := by
    rw [← zpow_natCast q ((i + 1) ^ 2), ← zpow_natCast q (i ^ 2), ← zpow_neg, ← zpow_add₀ hq0.ne']
    congr 1; push_cast; ring
  have heta : etaFin (i + 1) (q ^ 2) = etaFin i (q ^ 2) * (1 - q ^ (-2 * ((i + 1 : ℕ) : ℤ))) := by
    rw [etaFin_succ_zpow, ← zpow_natCast q 2, ← zpow_mul,
      show ((2 : ℕ) : ℤ) * -((i + 1 : ℕ) : ℤ) = -2 * ((i + 1 : ℕ) : ℤ) by push_cast; ring]
  have h1q : 1 - q ^ (-2 * ((i + 1 : ℕ) : ℤ)) ≠ 0 := by
    rw [ne_eq, sub_eq_zero,
      show (-2 * ((i + 1 : ℕ) : ℤ)) = -((2 * (i + 1) : ℕ) : ℤ) by push_cast; ring,
      zpow_neg, zpow_natCast]
    exact ne_of_gt (inv_lt_one_of_one_lt₀ (one_lt_pow₀ hq (by omega)))
  rw [hpow, heta]
  field_simp [(pow_pos hq0 _).ne', etaFin_ne_zero hq2 i, h1q, (zpow_pos hq0 _).ne']

/-- Detailed balance: `transHer q` is reversible with respect to `piHer q` for `1 < q`. -/
theorem transHer_isReversible {q : ℝ} (hq : 1 < q) : IsReversible (transHer q) (piHer q) :=
  fun i j ↦ by
    by_cases h1 : j = i + 1; · subst h1; exact piHer_succ_balance hq i
    by_cases h2 : j = i; · subst h2; rfl
    by_cases h3 : i = j + 1; · subst h3; exact (piHer_succ_balance hq j).symm
    rcases lt_or_gt_of_ne h2 with _ | _
    · rw [transHer_eq_zero_of_succ_lt q (by omega), transHer_eq_zero_of_lt_succ q (by omega),
        mul_zero, mul_zero]
    · rw [transHer_eq_zero_of_lt_succ q (by omega), transHer_eq_zero_of_succ_lt q (by omega),
        mul_zero, mul_zero]

/-- The bounded self-adjoint Markov operator `P_her` acting on `WeightedL2 (piHer_pos hq)`. -/
def herOp {q : ℝ} (hq : 1 < q) : WeightedL2 (piHer_pos hq) →L[ℂ] WeightedL2 (piHer_pos hq) :=
  markovOp (piHer_pos hq) (transHer_isMarkovMatrix hq) (transHer_isReversible hq)

theorem herOp_def {q : ℝ} (hq : 1 < q) : herOp hq =
    markovOp (piHer_pos hq) (transHer_isMarkovMatrix hq) (transHer_isReversible hq) := by rfl

@[simp, grind =]
theorem herOp_apply {q : ℝ} (hq : 1 < q) (μ : WeightedL2 (piHer_pos hq)) (j : ℕ) :
    herOp hq μ j = ∑' i, μ i * (transHer q i j : ℂ) := markovOp_apply (piHer_pos hq) _ _ μ j

theorem herOp_isSymmetric {q : ℝ} (hq : 1 < q) :
    (herOp hq : WeightedL2 (piHer_pos hq) →ₗ[ℂ] _).IsSymmetric :=
  isSymmetric_markovOp (piHer_pos hq) _ _

theorem herOp_isSelfAdjoint {q : ℝ} (hq : 1 < q) : IsSelfAdjoint (herOp hq) :=
  isSelfAdjoint_markovOp (piHer_pos hq) _ _

theorem norm_herOp_le_one {q : ℝ} (hq : 1 < q) : ‖herOp hq‖ ≤ 1 :=
  norm_markovOp_le_one (piHer_pos hq) _ _

end HermitianMarkov

/-! ### Section 2: Scaling Vectors $\pi_{\mathrm{her}} \circ (-q)^k$ and Eigenvectors -/

section PolynomialEigenvectors

/-- Summability of `‖(-(q : ℂ)) ^ (k * l)‖ ^ 2 * piHer q l` via `piHer_le`. -/
theorem summable_pow_sq_mul_piHer {q : ℝ} (hq : 1 < q) (k : ℕ) :
    Summable fun l : ℕ ↦ ‖(-(q : ℂ)) ^ (k * l)‖ ^ 2 * piHer q l := by
  have hq0 : 0 < q := zero_lt_one.trans hq; let J := 2 * k + 1
  refine (summable_nat_add_iff J).mp (Summable.of_nonneg_of_le
    (fun _ ↦ mul_nonneg (sq_nonneg _) (piHer_pos hq _).le) (fun j ↦ ?_)
    ((summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hq)).mul_left
      (betaQ q / etaInf (q ^ 2))))
  rw [norm_pow, norm_neg, Complex.norm_real, Real.norm_of_nonneg hq0.le, ← pow_mul]
  refine (mul_le_mul_of_nonneg_left (piHer_le hq (j + J)) (pow_nonneg hq0.le _)).trans ?_
  rw [div_eq_mul_inv, mul_left_comm, ← zpow_natCast q (k * (j + J) * 2),
    ← zpow_natCast q ((j + J) ^ 2), ← zpow_neg, ← zpow_add₀ hq0.ne']
  have hexp : ((k * (j + J) * 2 : ℕ) : ℤ) + -(((j + J) ^ 2 : ℕ) : ℤ) ≤ -(j : ℤ) := by
    zify; dsimp [J]; nlinarith [Nat.zero_le j, Nat.zero_le k]
  refine mul_le_mul_of_nonneg_left
    ((zpow_le_zpow_right₀ hq.le hexp).trans_eq (by rw [zpow_neg, zpow_natCast, inv_pow]))
    (div_pos (betaQ_pos hq) (etaInf_pos (one_lt_pow₀ hq two_ne_zero))).le

/-- The scaling vector `(π_her ∘ (-q)^k)(l) = π_her(l) * (-q)^{kl}` in
`WeightedL2 (piHer_pos hq)`. -/
def herScaleVec {q : ℝ} (hq : 1 < q) (k : ℕ) : WeightedL2 (piHer_pos hq) :=
  piScale (piHer_pos hq) (fun l ↦ (-(q : ℂ)) ^ (k * l)) (summable_pow_sq_mul_piHer hq k)

@[simp, grind =]
theorem herScaleVec_apply {q : ℝ} (hq : 1 < q) (k l : ℕ) :
    herScaleVec hq k l = (piHer q l : ℂ) * (-(q : ℂ)) ^ (k * l) :=
  piScale_apply (piHer_pos hq) _ _ l

theorem herScaleVec_apply_pow {q : ℝ} (hq : 1 < q) (k l : ℕ) :
    herScaleVec hq k l = (piHer q l : ℂ) * ((-(q : ℂ)) ^ k) ^ l := by
  rw [herScaleVec_apply, pow_mul]

theorem herScaleVec_zero {q : ℝ} (hq : 1 < q) :
    herScaleVec hq 0 = piVec (piHer_pos hq) (summable_piHer hq) := by ext l; simp

/-- The family `(herScaleVec hq k)_{k ∈ ℕ}` is linearly independent over `ℂ`. -/
theorem linearIndependent_herScaleVec {q : ℝ} (hq : 1 < q) :
    LinearIndependent ℂ (herScaleVec hq) := by
  rw [linearIndependent_iff']; intro s c hsum
  let P : Polynomial ℂ := ∑ i ∈ s, Polynomial.C (c i) * Polynomial.X ^ i
  have hroot : ∀ l : ℕ, P.eval ((-(q : ℂ)) ^ l) = 0 := fun l ↦ by
    have hpt := congrFun (congrArg DFunLike.coe hsum) l
    simp only [WeightedL2.sum_apply, WeightedL2.smul_apply, herScaleVec_apply,
      WeightedL2.zero_apply] at hpt
    simp only [P, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    refine mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (piHer_ne_zero hq l)) ?_
    rw [mul_zero, ← hpt, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [← pow_mul, mul_comm l i]; ring
  have hinj : Function.Injective (fun l : ℕ ↦ (-(q : ℂ)) ^ l) := fun a b hab ↦ by
    have hnorm := congrArg norm hab
    simp only [norm_pow, norm_neg, Complex.norm_real,
      Real.norm_of_nonneg (zero_lt_one.trans hq).le] at hnorm
    exact StrictMono.injective (fun _ _ h ↦ pow_lt_pow_right₀ hq h) hnorm
  have hP0 : P = 0 := by
    by_contra hne
    have hsub : (Finset.range (P.natDegree + 1)).image (fun l : ℕ ↦ (-(q : ℂ)) ^ l) ⊆
        P.roots.toFinset := fun z hz ↦ by
      rw [Finset.mem_image] at hz; obtain ⟨l, _, rfl⟩ := hz
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot]; exact hroot l
    have := Polynomial.card_roots' P
    have := (Finset.card_range _).symm.trans_le
      ((Finset.card_image_of_injective _ hinj).symm.trans_le
        ((Finset.card_le_card hsub).trans (Multiset.toFinset_card_le _)))
    omega
  intro i hi; simpa [P, Polynomial.coeff_sum, Polynomial.coeff_C_mul_X_pow, hi] using
    congrArg (fun Q : Polynomial ℂ ↦ Q.coeff i) hP0

private lemma sum_transHer_mul_neg_qpow {q : ℝ} (hq : 1 < q) (i l : ℕ) :
    ∑ j ∈ Finset.range (l + 2), transHer q l j * (-q) ^ (i * j) - (-q) ^ (i * l) =
      ((-q) ^ (-(i : ℤ)) - 1 +
        (-((-q) ^ (-(i : ℤ)) - 1) + q⁻¹ * ((-q) ^ i - 1)) * q ^ (-2 * (l : ℤ))) *
        (-q) ^ (i * l) := by
  have hq0 : 0 < q := zero_lt_one.trans hq; have hnq0 : (-q : ℝ) ≠ 0 := neg_ne_zero.mpr hq0.ne'
  rw [Finset.sum_range_succ, Finset.sum_range_succ]
  cases l with
  | zero => simp; ring
  | succ r =>
    rw [Finset.sum_range_succ]
    have hz : ∑ j ∈ Finset.range r, transHer q (r + 1) j * (-q) ^ (i * j) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        rw [transHer_eq_zero_of_succ_lt q (by have := Finset.mem_range.mp hj; omega), zero_mul]
    have hqm : (-q) ^ (i * r) = (-q) ^ (-(i : ℤ)) * (-q) ^ (i * (r + 1)) := by
      rw [← zpow_natCast (-q) (i * r), ← zpow_natCast (-q) (i * (r + 1)), ← zpow_add₀ hnq0]
      congr 1; push_cast; ring
    have hqp : (-q) ^ (i * (r + 1 + 1)) = (-q) ^ i * (-q) ^ (i * (r + 1)) := by
      rw [← pow_add]; congr 1; ring
    have hqstep : q ^ (-2 * ((r + 1 : ℕ) : ℤ) - 1) = q ^ (-2 * ((r + 1 : ℕ) : ℤ)) * q⁻¹ := by
      rw [sub_eq_add_neg, zpow_add₀ hq0.ne', zpow_neg_one]
    rw [hz, zero_add, transHer_succ_left, transHer_self, transHer_succ_right, hqm, hqp, hqstep,
      zpow_neg_one]; ring

private lemma herOp_herScaleVec_apply {q : ℝ} (hq : 1 < q) (i l : ℕ) :
    herOp hq (herScaleVec hq i) l = (piHer q l : ℂ) *
      ((∑ j ∈ Finset.range (l + 2), transHer q l j * (-q) ^ (i * j) : ℝ) : ℂ) := by
  have hrev_term : ∀ j : ℕ, herScaleVec hq i j * (transHer q j l : ℂ) =
      (piHer q l : ℂ) * ((transHer q l j * (-q) ^ (i * j) : ℝ) : ℂ) := fun j ↦ by
    have hrev : (piHer q j : ℂ) * (transHer q j l : ℂ) =
        (piHer q l : ℂ) * (transHer q l j : ℂ) := by
      exact_mod_cast transHer_isReversible hq j l
    rw [herScaleVec_apply]; push_cast; linear_combination ((-(q : ℂ)) ^ (i * j)) * hrev
  rw [herOp_apply]; simp_rw [hrev_term, Complex.ofReal_sum, tsum_mul_left]; congr 1
  refine tsum_eq_sum fun j hj ↦ ?_; rw [Finset.mem_range, not_lt] at hj
  rw [transHer_eq_zero_of_lt_succ q (by omega), zero_mul, Complex.ofReal_zero]

private lemma zpow_neg_two_mul_neg_qpow {q : ℝ} (hq : 1 < q) (j l : ℕ) :
    q ^ (-2 * (l : ℤ)) * (-q) ^ ((j + 2) * l) = (-q) ^ (j * l) := by
  have hq0 : 0 < q := zero_lt_one.trans hq; have hnq0 : (-q : ℝ) ≠ 0 := neg_ne_zero.mpr hq0.ne'
  have h2 : q ^ (2 : ℤ) = (-q) ^ (2 : ℤ) := by
    change q ^ ((2 : ℕ) : ℤ) = (-q) ^ ((2 : ℕ) : ℤ); rw [zpow_natCast, zpow_natCast, neg_sq]
  rw [show (-2 * (l : ℤ)) = (2 : ℤ) * (-(l : ℤ)) by ring, zpow_mul, h2, ← zpow_mul,
    ← zpow_natCast (-q) ((j + 2) * l), ← zpow_add₀ hnq0,
    show (2 : ℤ) * (-(l : ℤ)) + (((j + 2) * l : ℕ) : ℤ) = ((j * l : ℕ) : ℤ) by push_cast; ring,
    zpow_natCast]

/-- Explicit action of `herOp hq` on `herScaleVec hq 0`, `1`, and `j + 2` (2-step parity
decoupling). -/
theorem herOp_herScaleVec_zero {q : ℝ} (hq : 1 < q) :
    herOp hq (herScaleVec hq 0) = herScaleVec hq 0 := by
  rw [herScaleVec_zero]; exact markovOp_piVec (piHer_pos hq) _ _ (summable_piHer hq)

theorem herOp_herScaleVec_one {q : ℝ} (hq : 1 < q) :
    herOp hq (herScaleVec hq 1) = (((-q : ℝ) ^ (-1 : ℤ) : ℝ) : ℂ) • herScaleVec hq 1 := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  ext l; rw [herOp_herScaleVec_apply hq 1 l, WeightedL2.smul_apply, herScaleVec_apply]
  have h0 : -((-q) ^ (-1 : ℤ) - 1) + q⁻¹ * ((-q) ^ 1 - 1) = 0 := by
    rw [zpow_neg_one, inv_neg, pow_one]; field_simp [hq0.ne']; ring
  have hid := sum_transHer_mul_neg_qpow hq 1 l; rw [Nat.cast_one, h0, zero_mul, add_zero] at hid
  rw [show ∑ j ∈ Finset.range (l + 2), transHer q l j * (-q) ^ (1 * j) =
    (-q) ^ (-1 : ℤ) * (-q) ^ (1 * l) by linarith]
  push_cast; ring

theorem herOp_herScaleVec_add_two {q : ℝ} (hq : 1 < q) (j : ℕ) :
    herOp hq (herScaleVec hq (j + 2)) =
      (((-q : ℝ) ^ (-((j + 2 : ℕ) : ℤ)) : ℝ) : ℂ) • herScaleVec hq (j + 2) +
        ((-((-q) ^ (-((j + 2 : ℕ) : ℤ)) - 1) + q⁻¹ * ((-q) ^ (j + 2) - 1) : ℝ) : ℂ) •
          herScaleVec hq j := by
  ext l; rw [herOp_herScaleVec_apply hq (j + 2) l, WeightedL2.add_apply, WeightedL2.smul_apply,
    WeightedL2.smul_apply, herScaleVec_apply, herScaleVec_apply]
  have hid := sum_transHer_mul_neg_qpow hq (j + 2) l
  have hid' : ∑ x ∈ Finset.range (l + 2), transHer q l x * (-q) ^ ((j + 2) * x) =
      (-q) ^ (-((j + 2 : ℕ) : ℤ)) * (-q) ^ ((j + 2) * l) +
        (-((-q) ^ (-((j + 2 : ℕ) : ℤ)) - 1) + q⁻¹ * ((-q) ^ (j + 2) - 1)) *
          (q ^ (-2 * (l : ℤ)) * (-q) ^ ((j + 2) * l)) := by linarith
  rw [hid', zpow_neg_two_mul_neg_qpow hq j l]; push_cast; ring

/-- Backwards parity-decoupled recursive coefficients `a₀, ..., aₖ` constructing the
`(-q)^{-k}`-eigenvector of `P_her`. -/
def herEigenCoeff (q : ℝ) (k i : ℕ) : ℝ :=
  if h : i < k then
    -((-((-q) ^ (-((i + 2 : ℕ) : ℤ)) - 1) + q⁻¹ * ((-q) ^ (i + 2) - 1)) *
      herEigenCoeff q k (i + 2)) / ((-q) ^ (-(i : ℤ)) - (-q) ^ (-(k : ℤ)))
  else if i = k then 1 else 0
termination_by k - i
decreasing_by omega

theorem herEigenCoeff_self (q : ℝ) (k : ℕ) : herEigenCoeff q k k = 1 := by
  rw [herEigenCoeff]; simp

theorem herEigenCoeff_of_lt (q : ℝ) {k i : ℕ} (hi : k < i) : herEigenCoeff q k i = 0 := by
  rw [herEigenCoeff]; split_ifs <;> first | rfl | omega

theorem herEigenCoeff_one_zero (q : ℝ) : herEigenCoeff q 1 0 = 0 := by
  rw [herEigenCoeff]; simp [herEigenCoeff_of_lt q (by omega : 1 < 2)]

theorem herEigenCoeff_two_one (q : ℝ) : herEigenCoeff q 2 1 = 0 := by
  rw [herEigenCoeff]; simp [herEigenCoeff_of_lt q (by omega : 2 < 3)]

theorem herEigenCoeff_two_zero {q : ℝ} (hq : 1 < q) : herEigenCoeff q 2 0 = -(q + 1) := by
  have hq0 : 0 < q := zero_lt_one.trans hq; have hq2 : 1 < q ^ 2 := one_lt_pow₀ hq two_ne_zero
  have hden : 1 - (q ^ 2)⁻¹ ≠ 0 := by linarith [inv_lt_one_of_one_lt₀ hq2]
  have hneg : (-q) ^ (-((2 : ℕ) : ℤ)) = (q ^ 2)⁻¹ := by rw [zpow_neg, zpow_natCast, neg_sq]
  rw [herEigenCoeff]; simp only [show (0 : ℕ) < 2 by omega, ↓reduceDIte, Nat.cast_zero, neg_zero,
    zpow_zero, zero_add, herEigenCoeff_self, mul_one, hneg, neg_sq]
  field_simp [hq0.ne', hden]; ring

theorem herEigenCoeff_recurrence {q : ℝ} (hq : 1 < q) (k i : ℕ) (hi : i ≤ k) :
    ((-q) ^ (-(i : ℤ)) - (-q) ^ (-(k : ℤ))) * herEigenCoeff q k i +
      (-((-q) ^ (-((i + 2 : ℕ) : ℤ)) - 1) + q⁻¹ * ((-q) ^ (i + 2) - 1)) *
        herEigenCoeff q k (i + 2) = 0 := by
  rcases lt_or_eq_of_le hi with hik | rfl
  · have hden : (-q) ^ (-(i : ℤ)) - (-q) ^ (-(k : ℤ)) ≠ 0 := fun h0 ↦
      hik.ne (neg_zpow_inj hq (congrArg (fun r : ℝ ↦ (r : ℂ)) (sub_eq_zero.mp h0)))
    conv_lhs => rw [herEigenCoeff]
    simp only [hik, ↓reduceDIte]; field_simp [hden]; ring
  · rw [herEigenCoeff_of_lt q (by omega : i < i + 2)]; ring

/-- Explicit eigenvector `∑ i ≤ k, herEigenCoeff q k i • herScaleVec hq i` for `(-q)^{-k}`. -/
def herEigenvector {q : ℝ} (hq : 1 < q) (k : ℕ) : WeightedL2 (piHer_pos hq) :=
  ∑ i ∈ Finset.range (k + 1), (herEigenCoeff q k i : ℂ) • herScaleVec hq i

theorem herEigenvector_def {q : ℝ} (hq : 1 < q) (k : ℕ) :
    herEigenvector hq k =
      ∑ i ∈ Finset.range (k + 1), (herEigenCoeff q k i : ℂ) • herScaleVec hq i := by rfl

theorem herEigenvector_zero {q : ℝ} (hq : 1 < q) : herEigenvector hq 0 = herScaleVec hq 0 := by
  rw [herEigenvector_def, Finset.sum_range_one, herEigenCoeff_self, Complex.ofReal_one, one_smul]

theorem herEigenvector_one {q : ℝ} (hq : 1 < q) : herEigenvector hq 1 = herScaleVec hq 1 := by
  rw [herEigenvector_def, Finset.sum_range_succ, Finset.sum_range_one, herEigenCoeff_one_zero,
    herEigenCoeff_self, Complex.ofReal_zero, zero_smul, zero_add, Complex.ofReal_one, one_smul]

theorem herEigenvector_ne_zero {q : ℝ} (hq : 1 < q) (k : ℕ) : herEigenvector hq k ≠ 0 := fun h0 ↦ by
  have hli := (linearIndependent_iff'.mp (linearIndependent_herScaleVec hq))
    (Finset.range (k + 1)) (fun i ↦ (herEigenCoeff q k i : ℂ)) h0 k
    (Finset.mem_range.mpr (Nat.lt_succ_self k))
  rw [herEigenCoeff_self, Complex.ofReal_one] at hli; exact one_ne_zero hli

/-- `herEigenvector hq k` is an eigenvector of `herOp hq` with eigenvalue `(-q)^{-k}`. -/
theorem herOp_apply_eigenvector {q : ℝ} (hq : 1 < q) (k : ℕ) :
    herOp hq (herEigenvector hq k) =
      (((-q : ℝ) ^ (-(k : ℤ)) : ℝ) : ℂ) • herEigenvector hq k := by
  have hq0 : 0 < q := zero_lt_one.trans hq; ext l
  rw [herEigenvector_def, map_sum, WeightedL2.sum_apply, WeightedL2.smul_apply,
    WeightedL2.sum_apply]
  have hLHS : ∑ i ∈ Finset.range (k + 1),
      (herOp hq ((herEigenCoeff q k i : ℂ) • herScaleVec hq i)) l =
      (piHer q l : ℂ) * ((∑ i ∈ Finset.range (k + 1), herEigenCoeff q k i *
        (∑ j ∈ Finset.range (l + 2), transHer q l j * (-q) ^ (i * j)) : ℝ) : ℂ) := by
    simp only [map_smul, WeightedL2.smul_apply, herOp_herScaleVec_apply]
    rw [Complex.ofReal_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Complex.ofReal_mul]; ring
  have hRHS : (((-q : ℝ) ^ (-(k : ℤ)) : ℝ) : ℂ) * ∑ i ∈ Finset.range (k + 1),
      ((herEigenCoeff q k i : ℂ) • herScaleVec hq i) l =
      (piHer q l : ℂ) * ((∑ i ∈ Finset.range (k + 1),
        herEigenCoeff q k i * (-q) ^ (-(k : ℤ)) * (-q) ^ (i * l) : ℝ) : ℂ) := by
    simp only [WeightedL2.smul_apply, herScaleVec_apply, Complex.ofReal_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by push_cast; ring
  rw [hLHS, hRHS]; congr 1; congr 1; rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
  let g : ℕ → ℝ := fun i ↦ herEigenCoeff q k i *
    (-((-q) ^ (-(i : ℤ)) - 1) + q⁻¹ * ((-q) ^ i - 1)) * q ^ (-2 * (l : ℤ)) * (-q) ^ (i * l)
  have hsplit : ∀ i ∈ Finset.range (k + 1),
      herEigenCoeff q k i * (∑ j ∈ Finset.range (l + 2), transHer q l j * (-q) ^ (i * j)) -
        herEigenCoeff q k i * (-q) ^ (-(k : ℤ)) * (-q) ^ (i * l) =
      ((-q) ^ (-(i : ℤ)) - (-q) ^ (-(k : ℤ))) * herEigenCoeff q k i * (-q) ^ (i * l) + g i :=
    fun i _ ↦ by
      rw [show herEigenCoeff q k i *
            (∑ j ∈ Finset.range (l + 2), transHer q l j * (-q) ^ (i * j)) -
            herEigenCoeff q k i * (-q) ^ (-(k : ℤ)) * (-q) ^ (i * l) =
          herEigenCoeff q k i * ((∑ j ∈ Finset.range (l + 2), transHer q l j * (-q) ^ (i * j)) -
            (-q) ^ (i * l)) + herEigenCoeff q k i * (1 - (-q) ^ (-(k : ℤ))) * (-q) ^ (i * l) by
          ring, sum_transHer_mul_neg_qpow hq i l]; dsimp only [g]; ring
  have hg_zero : g 0 = 0 := by simp [g]
  have hg_one : g 1 = 0 := by
    have hz : -((-q) ^ (-1 : ℤ) - 1) + q⁻¹ * ((-q) ^ 1 - 1) = 0 := by
      rw [zpow_neg_one, inv_neg, pow_one]; field_simp [hq0.ne']; ring
    dsimp [g]; rw [hz, mul_zero, zero_mul, zero_mul]
  have hshift : ∑ i ∈ Finset.range (k + 1), g i = ∑ i ∈ Finset.range (k + 1), g (i + 2) := by
    rw [show ∑ i ∈ Finset.range (k + 1), g i = ∑ i ∈ Finset.range (k + 3), g i from by
        rw [Finset.sum_range_succ (n := k + 2), Finset.sum_range_succ (n := k + 1)]
        simp [g, herEigenCoeff_of_lt q (Nat.lt_succ_self k),
          herEigenCoeff_of_lt q (by omega : k < k + 2)],
      Finset.sum_range_succ', Finset.sum_range_succ', hg_zero, hg_one, add_zero, add_zero]
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, hshift, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  have hg2 : g (i + 2) =
      (-((-q) ^ (-((i + 2 : ℕ) : ℤ)) - 1) + q⁻¹ * ((-q) ^ (i + 2) - 1)) *
        herEigenCoeff q k (i + 2) * (-q) ^ (i * l) := by
    dsimp [g]
    rw [mul_assoc (herEigenCoeff q k (i + 2) * _), zpow_neg_two_mul_neg_qpow hq i l]; ring
  rw [hg2]; linear_combination (-q) ^ (i * l) *
    herEigenCoeff_recurrence hq k i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))

theorem hasEigenvector_herEigenvector {q : ℝ} (hq : 1 < q) (k : ℕ) :
    Module.End.HasEigenvector (herOp hq : Module.End ℂ (WeightedL2 (piHer_pos hq)))
      (((-q : ℝ) ^ (-(k : ℤ)) : ℝ) : ℂ) (herEigenvector hq k) :=
  ⟨Module.End.mem_eigenspace_iff.mpr (herOp_apply_eigenvector hq k), herEigenvector_ne_zero hq k⟩

/-- For every `k`, the first `k + 1` Hermitian eigenvectors and scaling vectors share the same span.
-/
theorem span_herEigenvector_Iic_eq {q : ℝ} (hq : 1 < q) (k : ℕ) :
    Submodule.span ℂ (herEigenvector hq '' Set.Iic k) =
      Submodule.span ℂ (herScaleVec hq '' Set.Iic k) := by
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · rintro _ ⟨j, hj, rfl⟩; rw [SetLike.mem_coe, herEigenvector_def]
    exact Submodule.sum_mem _ fun i hi ↦ Submodule.smul_mem _ _
      (Submodule.subset_span ⟨i, (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)).trans hj, rfl⟩)
  · rintro _ ⟨j, hj, rfl⟩; rw [SetLike.mem_coe]
    induction j using Nat.strong_induction_on with
    | ind r ih =>
      rw [show herScaleVec hq r = herEigenvector hq r -
          ∑ i ∈ Finset.range r, (herEigenCoeff q r i : ℂ) • herScaleVec hq i from by
        rw [herEigenvector_def, Finset.sum_range_succ, herEigenCoeff_self,
          Complex.ofReal_one, one_smul, add_sub_cancel_left]]
      exact Submodule.sub_mem _ (Submodule.subset_span ⟨r, hj, rfl⟩)
        (Submodule.sum_mem _ fun i hi ↦ Submodule.smul_mem _ _
          (ih i (Finset.mem_range.mp hi) ((Finset.mem_range.mp hi).le.trans hj)))

theorem span_herEigenvector_eq_span_herScaleVec {q : ℝ} (hq : 1 < q) :
    Submodule.span ℂ (Set.range (herEigenvector hq)) =
      Submodule.span ℂ (Set.range (herScaleVec hq)) := by
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · rintro _ ⟨k, rfl⟩; exact Submodule.span_mono (Set.image_subset_range _ _) (by
      rw [← span_herEigenvector_Iic_eq hq k]
      exact Submodule.subset_span ⟨k, Set.mem_Iic.mpr le_rfl, rfl⟩)
  · rintro _ ⟨k, rfl⟩; exact Submodule.span_mono (Set.image_subset_range _ _) (by
      rw [span_herEigenvector_Iic_eq hq k]
      exact Submodule.subset_span ⟨k, Set.mem_Iic.mpr le_rfl, rfl⟩)

end PolynomialEigenvectors

/-! ### Section 3: Eigenspaces, Completeness, and Spectrum -/

section SpectralAnalysis

/-- Any eigenvector of `herOp hq` vanishing at `0` vanishes identically. -/
theorem eq_zero_of_her_eigenvector_apply_zero {q : ℝ} (hq : 1 < q) {μ : ℂ}
    {v : WeightedL2 (piHer_pos hq)} (hv : herOp hq v = μ • v) (hv0 : v 0 = 0) : v = 0 := by
  refine WeightedL2.ext_apply fun i ↦ ?_; rw [WeightedL2.zero_apply]
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    cases i with
    | zero => exact hv0
    | succ k =>
      have hk := congrFun (congrArg DFunLike.coe hv) k
      rw [herOp_apply, WeightedL2.smul_apply, ih k (Nat.lt_succ_self k), mul_zero,
        tsum_eq_sum (s := Finset.range (k + 2)) fun j hj ↦ by
          rw [Finset.mem_range, not_lt] at hj
          rw [transHer_eq_zero_of_succ_lt q (by omega), Complex.ofReal_zero, mul_zero],
        Finset.sum_range_succ, Finset.sum_eq_zero fun j hj ↦
          by rw [ih j (Finset.mem_range.mp hj), zero_mul], zero_add] at hk
      exact (mul_eq_zero.mp hk).resolve_right
        (Complex.ofReal_ne_zero.mpr (transHer_succ_left_pos hq k).ne')

/-- Every eigenspace of `herOp hq` is at most one-dimensional. -/
theorem eigenspace_herOp_subsingleton_or_dim_one {q : ℝ} (hq : 1 < q) (μ : ℂ)
    {v w : WeightedL2 (piHer_pos hq)} (hv : herOp hq v = μ • v) (hw : herOp hq w = μ • w)
    (hw_ne : w ≠ 0) : v = (v 0 / w 0) • w := by
  have hw0 : w 0 ≠ 0 := fun h0 ↦ hw_ne (eq_zero_of_her_eigenvector_apply_zero hq hw h0)
  refine sub_eq_zero.mp (eq_zero_of_her_eigenvector_apply_zero hq
    (by rw [map_sub, map_smul, hv, hw, smul_sub, smul_comm])
    (by rw [WeightedL2.sub_apply, WeightedL2.smul_apply, div_mul_cancel₀ _ hw0, sub_self]))

theorem finrank_eigenspace_herOp_le_one {q : ℝ} (hq : 1 < q) (μ : ℂ) :
    Module.finrank ℂ (Module.End.eigenspace
      (herOp hq : Module.End ℂ (WeightedL2 (piHer_pos hq))) μ) ≤ 1 := by
  let ev : Module.End.eigenspace
      (herOp hq : Module.End ℂ (WeightedL2 (piHer_pos hq))) μ →ₗ[ℂ] ℂ :=
    { toFun v := (v : WeightedL2 (piHer_pos hq)) 0
      map_add' _ _ := WeightedL2.add_apply _ _ 0
      map_smul' _ _ := WeightedL2.smul_apply _ _ 0 }
  refine LinearMap.finrank_le_finrank_of_injective (f := ev) ?_ |>.trans_eq (by simp)
  rw [injective_iff_map_eq_zero]; intro ⟨v, hv⟩ h0; ext i
  rw [Module.End.mem_eigenspace_iff] at hv
  simp [eq_zero_of_her_eigenvector_apply_zero hq hv h0]

theorem eigenspace_herOp_eq_span {q : ℝ} (hq : 1 < q) (k : ℕ) :
    Module.End.eigenspace (herOp hq : Module.End ℂ (WeightedL2 (piHer_pos hq)))
        (((-q : ℝ) ^ (-(k : ℤ)) : ℝ) : ℂ) = Submodule.span ℂ {herEigenvector hq k} := by
  refine le_antisymm (fun v hv ↦ ?_) (Submodule.span_le.mpr
    (Set.singleton_subset_iff.mpr (hasEigenvector_herEigenvector hq k).1))
  rw [eigenspace_herOp_subsingleton_or_dim_one hq (((-q : ℝ) ^ (-(k : ℤ)) : ℝ) : ℂ)
    (Module.End.mem_eigenspace_iff.mp hv) (herOp_apply_eigenvector hq k)
    (herEigenvector_ne_zero hq k)]
  exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)

private def tailErr (q : ℝ) (N r : ℕ) : ℝ :=
  (q⁻¹) ^ ((r + 1) ^ 2) * |∑ k ∈ Finset.range (N + 1), eulerBAlt q k * (-q) ^ (k * (r + 1))| ^ 2

private lemma eulerBAlt_part1_bound {q : ℝ} (hq : 1 < q) {N r : ℕ} (hrN : r < N) :
    tailErr q N r ≤ ((etaInf q)⁻¹ * (1 - q⁻¹)⁻¹) ^ 2 * (q⁻¹) ^ (N + 1) * (q⁻¹) ^ ((N - r) ^ 2) := by
  have hq0 : 0 < q := zero_lt_one.trans hq; have hs0 := hasSum_eulerBAlt_mul_pow hq (Nat.succ_pos r)
  have hs_tail : Summable fun s : ℕ ↦ eulerBAlt q (N + 1 + s) * (-q) ^ ((N + 1 + s) * (r + 1)) :=
    ((summable_nat_add_iff (N + 1)).mpr hs0.summable).congr fun s ↦ by
      simp [add_comm (N + 1) s, Nat.succ_eq_add_one]
  have heq_neg : ∑ k ∈ Finset.range (N + 1), eulerBAlt q k * (-q) ^ (k * (r + 1)) =
      -∑' s : ℕ, eulerBAlt q (N + 1 + s) * (-q) ^ ((N + 1 + s) * (r + 1)) := by
    have hts : ∑' i : ℕ, eulerBAlt q (i + (N + 1)) * (-q) ^ ((i + (N + 1)) * (r + 1)) =
        ∑' s : ℕ, eulerBAlt q (N + 1 + s) * (-q) ^ ((N + 1 + s) * (r + 1)) :=
      tsum_congr fun s ↦ by rw [add_comm s (N + 1)]
    linarith [hs0.summable.sum_add_tsum_nat_add (N + 1), hts,
      show ∑' k : ℕ, eulerBAlt q k * (-q) ^ (k * (r + 1)) = 0 from
        by simpa only [Nat.succ_eq_add_one] using hs0.tsum_eq]
  let d₀ := (N + 1) * ((N + 1) + 1) / 2
  let A : ℝ := (etaInf q)⁻¹ * q ^ (((N + 1) * (r + 1) : ℤ) - (d₀ : ℤ))
  have hterm_le : ∀ s : ℕ, ‖eulerBAlt q (N + 1 + s) * (-q) ^ ((N + 1 + s) * (r + 1))‖ ≤
      A * (q⁻¹) ^ s := fun s ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_of_pos hq0]
    let ds := (N + 1 + s) * ((N + 1 + s) + 1) / 2
    have hd_eq : (2 * ds : ℤ) = ((N + 1 + s : ℤ) * (N + 1 + s + 1)) := by
      exact_mod_cast two_mul_tri (N + 1 + s)
    have hd0_eq : (2 * d₀ : ℤ) = ((N + 1 : ℤ) * (N + 1 + 1)) := by
      exact_mod_cast two_mul_tri (N + 1)
    have hexp : (((N + 1 + s) * (r + 1) : ℤ) - (ds : ℤ)) ≤
        (((N + 1) * (r + 1) : ℤ) - (d₀ : ℤ)) - (s : ℤ) := by
      have h2 : 0 ≤ (s : ℤ) * (2 * (N - r : ℤ) + (s : ℤ) - 1) :=
        mul_nonneg (Nat.cast_nonneg s) (by omega)
      nlinarith
    refine (mul_le_mul_of_nonneg_right (abs_eulerBAlt_le hq (N + 1 + s)) (by positivity)).trans ?_
    rw [div_eq_mul_inv, ← zpow_natCast q ds, ← zpow_neg, ← zpow_natCast q,
      mul_assoc (etaInf q)⁻¹, ← zpow_add₀ hq0.ne', add_comm (-(ds : ℤ)), ← sub_eq_add_neg]
    refine (mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ hq.le hexp)
      (inv_nonneg.mpr (etaInf_pos hq).le)).trans_eq ?_
    rw [sub_eq_add_neg, zpow_add₀ hq0.ne', zpow_neg, zpow_natCast, inv_pow]; dsimp [A]; ring
  have hgeom_sum : Summable fun s : ℕ ↦ A * (q⁻¹) ^ s :=
    (summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hq)).mul_left A
  have htail_abs : |∑ k ∈ Finset.range (N + 1), eulerBAlt q k * (-q) ^ (k * (r + 1))| ≤
      A * (1 - q⁻¹)⁻¹ := by
    rw [heq_neg, abs_neg, ← Real.norm_eq_abs]
    exact (norm_tsum_le_tsum_norm hs_tail.norm).trans ((hs_tail.norm.tsum_le_tsum hterm_le
      hgeom_sum).trans_eq (by rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity)
        (inv_lt_one_of_one_lt₀ hq)]))
  have hqcomb : (q⁻¹) ^ ((r + 1) ^ 2) * (q ^ (((N + 1) * (r + 1) : ℤ) - (d₀ : ℤ))) ^ 2 =
      (q⁻¹) ^ (N + 1) * (q⁻¹) ^ ((N - r) ^ 2) := by
    have hd0_eq : (2 * d₀ : ℤ) = ((N + 1 : ℤ) * (N + 1 + 1)) := by
      exact_mod_cast two_mul_tri (N + 1)
    rw [inv_pow, inv_pow, inv_pow, ← zpow_natCast q ((r + 1) ^ 2), ← zpow_natCast q (N + 1),
      ← zpow_natCast q ((N - r) ^ 2), ← zpow_neg, ← zpow_neg, ← zpow_neg,
      ← zpow_natCast (q ^ _) 2, ← zpow_mul, ← zpow_add₀ hq0.ne', ← zpow_add₀ hq0.ne']
    congr 1; push_cast at hd0_eq ⊢; rw [Nat.cast_sub hrN.le]; linarith
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) htail_abs 2)
    (by positivity)).trans_eq ?_
  dsimp [tailErr, A]; rw [mul_pow, mul_pow]
  linear_combination ((etaInf q)⁻¹ * (1 - q⁻¹)⁻¹) ^ 2 * hqcomb

private lemma eulerBAlt_part2_bound {q : ℝ} (hq : 1 < q) (N m : ℕ) :
    tailErr q N (m + N) ≤ ((etaInf q)⁻¹ * (1 - q⁻¹)⁻¹) ^ 2 * (q⁻¹) ^ (N + 1) * (q⁻¹) ^ m := by
  have hq0 : 0 < q := zero_lt_one.trans hq; let i := m + N + 1
  let dᵢ := (m + N) * (m + N + 1) / 2
  have hdᵢ_eq : (2 * dᵢ : ℤ) = ((i : ℤ) * ((i : ℤ) - 1)) := by
    dsimp [dᵢ, i]
    have h : 2 * ((m + N) * (m + N + 1) / 2) = (m + N + 1) * (m + N) := by
      rw [mul_comm (m + N + 1)]; exact two_mul_tri (m + N)
    zify at h; linarith
  have hterm : ∀ k ∈ Finset.range (N + 1),
      |eulerBAlt q k * (-q) ^ (k * i)| ≤ (etaInf q)⁻¹ * q ^ (dᵢ : ℤ) * (q⁻¹) ^ (i - 1 - k) := by
    intro k hk; have hki : k < i := by rw [Finset.mem_range] at hk; dsimp [i]; omega
    rw [abs_mul, abs_pow, abs_neg, abs_of_pos hq0]
    let dₖ := k * (k + 1) / 2
    have hdₖ_eq : (2 * dₖ : ℤ) = ((k : ℤ) * ((k : ℤ) + 1)) := by exact_mod_cast two_mul_tri k
    have hexp : ((k * i : ℤ) - (dₖ : ℤ)) ≤ (dᵢ : ℤ) - ((i - 1 - k : ℕ) : ℤ) := by
      have hd' : (1 : ℤ) ≤ (i : ℤ) - (k : ℤ) := by omega
      have hquad : 0 ≤ ((i : ℤ) - (k : ℤ) - 1) * ((i : ℤ) - (k : ℤ) - 2) := by
        by_cases h1 : (i : ℤ) - (k : ℤ) = 1
        · rw [h1]; norm_num
        · exact mul_nonneg (by omega) (by omega)
      have hcast : ((i - 1 - k : ℕ) : ℤ) = (i : ℤ) - 1 - (k : ℤ) := by omega
      linarith
    refine (mul_le_mul_of_nonneg_right (abs_eulerBAlt_le hq k) (by positivity)).trans ?_
    rw [div_eq_mul_inv, ← zpow_natCast q dₖ, ← zpow_neg, ← zpow_natCast q, mul_assoc (etaInf q)⁻¹,
      ← zpow_add₀ hq0.ne', add_comm (-(dₖ : ℤ)), ← sub_eq_add_neg]
    refine (mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ hq.le hexp)
      (inv_nonneg.mpr (etaInf_pos hq).le)).trans_eq ?_
    rw [sub_eq_add_neg, zpow_add₀ hq0.ne', zpow_neg, zpow_natCast, zpow_natCast, ← inv_pow]; ring
  have hsum_geom : ∑ k ∈ Finset.range (N + 1), (q⁻¹) ^ (i - 1 - k) ≤ (1 - q⁻¹)⁻¹ := by
    have hinj : Set.InjOn (fun k : ℕ ↦ i - 1 - k) (Finset.range (N + 1)) := fun a ha b hb hab ↦ by
      rw [Finset.mem_coe, Finset.mem_range] at ha hb; dsimp [i] at hab ⊢; omega
    have hsub : (Finset.range (N + 1)).image (fun k : ℕ ↦ i - 1 - k) ⊆ Finset.range (i + 1) := by
      intro r hr; rw [Finset.mem_image] at hr; obtain ⟨k, _, rfl⟩ := hr
      rw [Finset.mem_range]; omega
    exact (Finset.sum_image hinj).symm.trans_le ((Finset.sum_le_sum_of_subset_of_nonneg hsub
      fun _ _ _ ↦ by positivity).trans (((summable_geometric_of_lt_one (by positivity)
        (inv_lt_one_of_one_lt₀ hq)).sum_le_tsum _ fun _ _ ↦ by positivity).trans_eq
        (tsum_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hq))))
  have hpoly : |∑ k ∈ Finset.range (N + 1), eulerBAlt q k * (-q) ^ (k * i)| ≤
      (etaInf q)⁻¹ * (1 - q⁻¹)⁻¹ * q ^ (dᵢ : ℤ) :=
    ((Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hterm).trans_eq
      (Finset.mul_sum _ _ _).symm)).trans ((mul_le_mul_of_nonneg_left hsum_geom
        (mul_nonneg (inv_nonneg.mpr (etaInf_pos hq).le) (zpow_pos hq0 _).le)).trans_eq
        (by ring))
  have hqcomb : (q⁻¹) ^ (i ^ 2) * (q ^ (dᵢ : ℤ)) ^ 2 = (q⁻¹) ^ (N + 1) * (q⁻¹) ^ m := by
    rw [inv_pow, inv_pow, inv_pow, ← zpow_natCast q (i ^ 2), ← zpow_natCast q (N + 1),
      ← zpow_natCast q m, ← zpow_neg, ← zpow_neg, ← zpow_neg, ← zpow_natCast (q ^ _) 2,
      ← zpow_mul, ← zpow_add₀ hq0.ne', ← zpow_add₀ hq0.ne']
    congr 1; dsimp [i] at hdᵢ_eq ⊢; linarith
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hpoly 2)
    (by positivity)).trans_eq ?_
  change (q⁻¹) ^ (i ^ 2) * _ = _; rw [mul_pow]
  linear_combination ((etaInf q)⁻¹ * (1 - q⁻¹)⁻¹) ^ 2 * hqcomb

private lemma summable_tailErr {q : ℝ} (hq : 1 < q) (N : ℕ) : Summable (tailErr q N) := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  refine (summable_nat_add_iff N).mp (Summable.of_nonneg_of_le (fun _ ↦ by
      dsimp [tailErr]; positivity) (eulerBAlt_part2_bound hq N)
    ((summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hq)).mul_left _))

private lemma tendsto_tail_eulerBAlt_sum {q : ℝ} (hq : 1 < q) :
    Tendsto (fun N : ℕ ↦ ∑' r : ℕ, tailErr q N r) atTop (nhds 0) := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hQ_sum : Summable fun j : ℕ ↦ (q⁻¹) ^ (j ^ 2) := Summable.of_nonneg_of_le
    (fun _ ↦ by positivity) (fun j ↦ pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀
      hq.le) (Nat.le_self_pow two_ne_zero j))
    (summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hq))
  let C := ((etaInf q)⁻¹ * (1 - q⁻¹)⁻¹) ^ 2
  let B := C * ((∑' j : ℕ, (q⁻¹) ^ (j ^ 2)) + (1 - q⁻¹)⁻¹)
  refine squeeze_zero_norm' (a := fun N : ℕ ↦ B * (q⁻¹) ^ (N + 1)) ?_ (by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
      (inv_lt_one_of_one_lt₀ hq)).comp (tendsto_add_atTop_nat 1)).const_mul B)
  refine Eventually.of_forall fun N ↦ ?_
  have hf_sum := summable_tailErr hq N
  rw [Real.norm_of_nonneg (tsum_nonneg fun _ ↦ by dsimp [tailErr]; positivity),
    ← hf_sum.sum_add_tsum_nat_add N]
  have hpart1 : ∑ r ∈ Finset.range N, tailErr q N r ≤
      C * (∑' j : ℕ, (q⁻¹) ^ (j ^ 2)) * (q⁻¹) ^ (N + 1) := by
    have hsum1 := Finset.sum_le_sum fun r (hr : r ∈ Finset.range N) ↦
      eulerBAlt_part1_bound hq (Finset.mem_range.mp hr)
    rw [← Finset.mul_sum] at hsum1
    have hinj : Set.InjOn (fun r : ℕ ↦ N - r) (Finset.range N) := fun a ha b hb hab ↦ by
      rw [Finset.mem_coe, Finset.mem_range] at ha hb; simp only at hab; omega
    have hsub : (Finset.range N).image (fun r : ℕ ↦ N - r) ⊆ Finset.range (N + 1) := fun j hj ↦ by
      rw [Finset.mem_image] at hj; obtain ⟨r, hr, rfl⟩ := hj; rw [Finset.mem_range] at hr ⊢; omega
    exact (hsum1.trans (mul_le_mul_of_nonneg_left (((Finset.sum_image hinj).symm).trans_le
      ((Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity).trans
        (hQ_sum.sum_le_tsum _ fun _ _ ↦ by positivity))) (by positivity))).trans_eq (by ring)
  have hpart2 : ∑' m : ℕ, tailErr q N (m + N) ≤ C * (1 - q⁻¹)⁻¹ * (q⁻¹) ^ (N + 1) := by
    rw [← show ∑' m : ℕ, C * (q⁻¹) ^ (N + 1) * (q⁻¹) ^ m = C * (1 - q⁻¹)⁻¹ * (q⁻¹) ^ (N + 1)
      from by
        rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hq)]
        ring]
    exact ((summable_nat_add_iff N).mpr hf_sum).tsum_le_tsum (eulerBAlt_part2_bound hq N)
      ((summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hq)).mul_left _)
  exact (add_le_add hpart1 hpart2).trans_eq (by dsimp [B]; ring)

/-- The point mass `δ₀` lies in the closed span of `{π_her ∘ (-q)^k | k : ℕ}` in
`WeightedL2 (piHer_pos hq)`. -/
theorem delta_zero_mem_closure_span_herScaleVec {q : ℝ} (hq : 1 < q) :
    delta (piHer_pos hq) 0 ∈
      (Submodule.span ℂ (Set.range (herScaleVec hq))).topologicalClosure := by
  let Pinf : ℝ := TauCeti.qPochhammerInf (-q)⁻¹ (-q)⁻¹
  have hPinf_ne : Pinf ≠ 0 := qPochhammerInf_neg_inv_ne_zero hq
  have hpi0_pos := piHer_pos hq 0; let c : ℕ → ℝ := fun k ↦ eulerBAlt q k / (Pinf * piHer q 0)
  let v : ℕ → WeightedL2 (piHer_pos hq) := fun N ↦
    ∑ k ∈ Finset.range (N + 1), (c k : ℂ) • herScaleVec hq k
  have hterm0 : Tendsto (fun N : ℕ ↦
      ‖v N 0 - delta (piHer_pos hq) 0 0‖ ^ 2 / piHer q 0) atTop (nhds 0) := by
    rw [show (fun N : ℕ ↦ ‖v N 0 - delta (piHer_pos hq) 0 0‖ ^ 2 / piHer q 0) =
        fun N : ℕ ↦ (Pinf⁻¹ * (∑ k ∈ Finset.range (N + 1), eulerBAlt q k) - 1) ^ 2 /
          piHer q 0 from funext fun N ↦ by
      rw [show v N 0 = ((Pinf⁻¹ * ∑ k ∈ Finset.range (N + 1), eulerBAlt q k : ℝ) : ℂ) from by
        simp only [v, WeightedL2.sum_apply, WeightedL2.smul_apply, herScaleVec_apply, mul_zero,
          pow_zero, mul_one, c, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_inv,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        push_cast; field_simp [hPinf_ne, hpi0_pos.ne']
        exact mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr hpi0_pos.ne'), delta_apply]
      simp only [↓reduceIte, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs, sq_abs]]
    have hlim : (Pinf⁻¹ * TauCeti.qPochhammerInf (-q)⁻¹ (-q)⁻¹ - 1) ^ 2 / piHer q 0 = 0 := by
      rw [inv_mul_cancel₀ hPinf_ne, sub_self, zero_pow two_ne_zero, zero_div]
    exact hlim ▸ (((((hasSum_eulerBAlt_one hq).tendsto_sum_nat.comp
      (tendsto_add_atTop_nat 1)).const_mul Pinf⁻¹).sub_const 1).pow 2).div_const (piHer q 0)
  have hterm_tail : Tendsto (fun N : ℕ ↦
      ∑' r : ℕ, ‖v N (r + 1) - delta (piHer_pos hq) 0 (r + 1)‖ ^ 2 /
        piHer q (r + 1)) atTop (nhds 0) := by
    let K : ℝ := (betaQ q / etaInf (q ^ 2)) * (Pinf * piHer q 0)⁻¹ ^ 2
    refine squeeze_zero (fun N ↦ tsum_nonneg fun r ↦
      div_nonneg (sq_nonneg _) (piHer_pos hq (r + 1)).le) (fun N ↦ ?_)
      (by simpa only [mul_zero] using (tendsto_tail_eulerBAlt_sum hq).const_mul K)
    have heq : (fun r : ℕ ↦ ‖v N (r + 1) - delta (piHer_pos hq) 0 (r + 1)‖ ^ 2 /
        piHer q (r + 1)) = fun r : ℕ ↦ (Pinf * piHer q 0)⁻¹ ^ 2 * piHer q (r + 1) *
          |∑ k ∈ Finset.range (N + 1), eulerBAlt q k * (-q) ^ (k * (r + 1))| ^ 2 :=
      funext fun r ↦ by
        rw [show v N (r + 1) - delta (piHer_pos hq) 0 (r + 1) =
            (((Pinf * piHer q 0)⁻¹ * piHer q (r + 1) *
              ∑ k ∈ Finset.range (N + 1), eulerBAlt q k * (-q) ^ (k * (r + 1)) : ℝ) : ℂ) from by
          rw [delta_apply]; simp only [Nat.succ_ne_zero, ↓reduceIte, sub_zero, v,
            WeightedL2.sum_apply, WeightedL2.smul_apply, herScaleVec_apply, c, Complex.ofReal_mul,
            Complex.ofReal_sum, Complex.ofReal_inv, Complex.ofReal_div, Complex.ofReal_neg,
            Complex.ofReal_pow, Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ ↦ by ring,
          Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul,
          abs_of_pos (piHer_pos hq (r + 1)), mul_pow, mul_pow, sq_abs]
        field_simp [(piHer_pos hq (r + 1)).ne']
    have hs_lhs : Summable fun r : ℕ ↦ ‖v N (r + 1) - delta (piHer_pos hq) 0 (r + 1)‖ ^ 2 /
        piHer q (r + 1) := ((summable_nat_add_iff 1).mpr (WeightedL2.summable_norm_sq_div
      (v N - delta (piHer_pos hq) 0))).congr fun r ↦ by simp [WeightedL2.sub_apply, add_comm r 1]
    rw [heq, ← tsum_mul_left]
    refine (heq ▸ hs_lhs).tsum_le_tsum (fun r ↦ ?_) ((summable_tailErr hq N).mul_left K)
    have hpi := piHer_le hq (r + 1); rw [div_eq_mul_inv, ← inv_pow] at hpi
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpi (sq_nonneg _))
      (sq_nonneg _)).trans_eq ?_
    dsimp [K, tailErr]; ring
  have hnorm_sq : Tendsto (fun N : ℕ ↦ ‖v N - delta (piHer_pos hq) 0‖ ^ 2) atTop (nhds 0) := by
    rw [show (fun N : ℕ ↦ ‖v N - delta (piHer_pos hq) 0‖ ^ 2) = fun N : ℕ ↦
        ‖v N 0 - delta (piHer_pos hq) 0 0‖ ^ 2 / piHer q 0 + ∑' r : ℕ,
          ‖v N (r + 1) - delta (piHer_pos hq) 0 (r + 1)‖ ^ 2 / piHer q (r + 1) from by
      ext N; rw [WeightedL2.norm_sq_eq_tsum]; simpa [WeightedL2.sub_apply] using
        (WeightedL2.summable_norm_sq_div (v N - delta (piHer_pos hq) 0)).tsum_eq_zero_add]
    simpa using hterm0.add hterm_tail
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe]
  exact mem_closure_of_tendsto (tendsto_iff_norm_sub_tendsto_zero.mpr (by
    simpa [Real.sqrt_sq (norm_nonneg _)] using hnorm_sq.sqrt)) (Eventually.of_forall fun N ↦
      Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩))

private lemma herOp_delta_eq {q : ℝ} (hq : 1 < q) (l : ℕ) :
    herOp hq (delta (piHer_pos hq) l) =
      (if l = 0 then 0 else (transHer q l (l - 1) : ℂ) • delta (piHer_pos hq) (l - 1)) +
        (transHer q l l : ℂ) • delta (piHer_pos hq) l +
        (transHer q l (l + 1) : ℂ) • delta (piHer_pos hq) (l + 1) := by
  ext j; rw [herOp_apply, WeightedL2.add_apply, WeightedL2.add_apply, WeightedL2.smul_apply,
    WeightedL2.smul_apply, tsum_eq_single l (fun i hi ↦ by simp [hi])]
  simp only [delta_apply, mul_one, mul_ite, mul_zero]; rcases eq_or_ne l 0 with rfl | hl
  · simp only [↓reduceIte, WeightedL2.zero_apply, zero_add]
    by_cases h0 : j = 0; · subst h0; simp
    by_cases h1 : j = 1; · subst h1; simp
    rw [transHer_eq_zero_of_lt_succ q (by omega)]; simp [h0, h1]
  · simp only [hl, ↓reduceIte, WeightedL2.smul_apply, delta_apply]
    by_cases hm1 : j = l - 1
    · subst hm1; simp [show ¬ l - 1 = l by omega, show ¬ l - 1 = l + 1 by omega]
    by_cases h0 : j = l; · subst h0; simp [hm1]
    by_cases hp1 : j = l + 1; · subst hp1; simp [hm1]
    rcases lt_or_gt_of_ne h0 with _ | _
    · rw [transHer_eq_zero_of_succ_lt q (by omega)]; simp [hm1, h0, hp1]
    · rw [transHer_eq_zero_of_lt_succ q (by omega)]; simp [hm1, h0, hp1]

private lemma herOp_mem_closure_span {q : ℝ} (hq : 1 < q) {v : WeightedL2 (piHer_pos hq)}
    (hv : v ∈ (Submodule.span ℂ (Set.range (herScaleVec hq))).topologicalClosure) :
    herOp hq v ∈ (Submodule.span ℂ (Set.range (herScaleVec hq))).topologicalClosure := by
  have hV_inv : ∀ w ∈ Submodule.span ℂ (Set.range (herScaleVec hq)),
      herOp hq w ∈ Submodule.span ℂ (Set.range (herScaleVec hq)) := fun w hw ↦ by
    rw [← span_herEigenvector_eq_span_herScaleVec hq] at hw ⊢
    refine Submodule.span_induction ?_ (by rw [map_zero]; exact Submodule.zero_mem _)
      (fun _ _ _ _ hx hy ↦ by rw [map_add]; exact Submodule.add_mem _ hx hy)
      (fun _ _ _ hx ↦ by rw [map_smul]; exact Submodule.smul_mem _ _ hx) hw
    rintro _ ⟨k, rfl⟩
    rw [herOp_apply_eigenvector]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe] at hv ⊢
  exact (closure_mono (by rintro _ ⟨w, hw, rfl⟩; exact hV_inv w hw))
    (image_closure_subset_closure_image (herOp hq).continuous ⟨v, hv, rfl⟩)

/-- Every point mass `δₗ` lies in the closed span of `{π_her ∘ (-q)^k | k : ℕ}`. -/
theorem delta_mem_closure_span_herScaleVec {q : ℝ} (hq : 1 < q) (l : ℕ) :
    delta (piHer_pos hq) l ∈
      (Submodule.span ℂ (Set.range (herScaleVec hq))).topologicalClosure := by
  induction l using Nat.strong_induction_on with
  | ind l ih =>
    cases l with
    | zero => exact delta_zero_mem_closure_span_herScaleVec hq
    | succ k =>
      have hk := ih k (Nat.lt_succ_self k)
      have hprev : (if k = 0 then (0 : WeightedL2 (piHer_pos hq))
          else (transHer q k (k - 1) : ℂ) • delta (piHer_pos hq) (k - 1)) ∈
          (Submodule.span ℂ (Set.range (herScaleVec hq))).topologicalClosure := by
        by_cases hk0 : k = 0; · simp [hk0]
        · simp only [hk0, ↓reduceIte]; exact Submodule.smul_mem _ _ (ih (k - 1) (by omega))
      have hrem := Submodule.sub_mem _ (Submodule.sub_mem _
        (herOp_mem_closure_span hq hk) hprev) (Submodule.smul_mem _ (transHer q k k : ℂ) hk)
      rw [show herOp hq (delta (piHer_pos hq) k) - (if k = 0 then 0 else
          (transHer q k (k - 1) : ℂ) • delta (piHer_pos hq) (k - 1)) -
          (transHer q k k : ℂ) • delta (piHer_pos hq) k =
          (transHer q k (k + 1) : ℂ) • delta (piHer_pos hq) (k + 1) from by
        rw [herOp_delta_eq hq k]; abel] at hrem
      have hinv := Submodule.smul_mem _ (transHer q k (k + 1) : ℂ)⁻¹ hrem
      rwa [smul_smul, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr
        (transHer_succ_right_pos hq k).ne'), one_smul] at hinv

/-- The linear span of `{π_her ∘ (-q)^k | k : ℕ}` is dense in `WeightedL2 (piHer_pos hq)`. -/
theorem span_herScaleVec_topologicalClosure {q : ℝ} (hq : 1 < q) :
    (Submodule.span ℂ (Set.range (herScaleVec hq))).topologicalClosure = ⊤ := by
  rw [eq_top_iff]; intro μ _
  have hhas : HasSum (fun l : ℕ ↦ μ l • delta (piHer_pos hq) l) μ := by
    refine (((WeightedL2.toLpEquiv (hπ := piHer_pos hq)).symm.toContinuousLinearEquiv :
      lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] WeightedL2 (piHer_pos hq)).hasSum
      (lp.hasSum_single ENNReal.ofNat_ne_top μ.toLp)).congr_fun fun l ↦ ?_
    ext r; change (μ l • delta (piHer_pos hq) l) r =
      ((WeightedL2.toLpEquiv (hπ := piHer_pos hq)).symm (lp.single 2 l (μ.toLp l))) r
    conv_lhs => rw [WeightedL2.smul_apply, delta_apply]
    conv_rhs => rw [WeightedL2.toLpEquiv_symm_apply, WeightedL2.coe_apply]
    dsimp only; by_cases hrl : r = l
    · subst hrl; rw [lp.single_apply, Pi.single_eq_same, ← WeightedL2.coe_apply]; simp
    · rw [lp.single_apply, Pi.single_eq_of_ne hrl, mul_zero]; simp [hrl]
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe]
  exact isClosed_closure.mem_of_tendsto hhas (Eventually.of_forall fun s ↦ by
    rw [← Submodule.topologicalClosure_coe]; exact Submodule.sum_mem _ fun l _ ↦
      Submodule.smul_mem _ _ (delta_mem_closure_span_herScaleVec hq l))

/-- Normalized polynomial eigenvector `k` in `WeightedL2 (piHer_pos hq)`. -/
def herEigenbasisVec {q : ℝ} (hq : 1 < q) (k : ℕ) : WeightedL2 (piHer_pos hq) :=
  (‖herEigenvector hq k‖ : ℂ)⁻¹ • herEigenvector hq k

theorem herEigenbasisVec_apply_op {q : ℝ} (hq : 1 < q) (k : ℕ) :
    herOp hq (herEigenbasisVec hq k) =
      (((-q : ℝ) ^ (-(k : ℤ)) : ℝ) : ℂ) • herEigenbasisVec hq k := by
  rw [herEigenbasisVec, map_smul, herOp_apply_eigenvector, smul_comm]

theorem herEigenbasisVec_orthonormal {q : ℝ} (hq : 1 < q) :
    Orthonormal ℂ (herEigenbasisVec hq) := by
  rw [orthonormal_iff_ite]; intro j k; by_cases hjk : j = k
  · subst hjk; have hne := norm_ne_zero_iff.mpr (herEigenvector_ne_zero hq j)
    dsimp only [herEigenbasisVec]
    rw [ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim), inner_smul_left, inner_smul_right,
      inner_self_eq_norm_sq_to_K, map_inv₀, Complex.conj_ofReal]; field_simp [hne]; norm_cast
  · simp only [hjk, ↓reduceIte]
    have heig_ne : (((-q : ℝ) ^ (-(j : ℤ)) : ℝ) : ℂ) ≠ (((-q : ℝ) ^ (-(k : ℤ)) : ℝ) : ℂ) :=
      fun heq ↦ hjk (neg_zpow_inj hq heq)
    have hsymm := herOp_isSymmetric hq (herEigenbasisVec hq j) (herEigenbasisVec hq k)
    change ⟪herOp hq (herEigenbasisVec hq j), herEigenbasisVec hq k⟫_ℂ =
      ⟪herEigenbasisVec hq j, herOp hq (herEigenbasisVec hq k)⟫_ℂ at hsymm
    rw [herEigenbasisVec_apply_op, herEigenbasisVec_apply_op, inner_smul_left, inner_smul_right,
      Complex.conj_ofReal] at hsymm
    exact (mul_eq_zero.mp (by linear_combination hsymm :
      (((((-q : ℝ) ^ (-(j : ℤ)) : ℝ) : ℂ) - (((-q : ℝ) ^ (-(k : ℤ)) : ℝ) : ℂ)) *
        ⟪herEigenbasisVec hq j, herEigenbasisVec hq k⟫_ℂ) = 0)).resolve_left
      (sub_ne_zero.mpr heig_ne)

theorem herEigenbasisVec_dense_span {q : ℝ} (hq : 1 < q) :
    (Submodule.span ℂ (Set.range (herEigenbasisVec hq))).topologicalClosure = ⊤ := by
  have hsp : Submodule.span ℂ (Set.range (herEigenbasisVec hq)) =
      Submodule.span ℂ (Set.range (herEigenvector hq)) := by
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨k, rfl⟩; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
    · rintro _ ⟨k, rfl⟩
      have hne : (‖herEigenvector hq k‖ : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (herEigenvector_ne_zero hq k))
      rw [show herEigenvector hq k = (‖herEigenvector hq k‖ : ℂ) • herEigenbasisVec hq k from by
        rw [herEigenbasisVec, smul_smul, mul_inv_cancel₀ hne, one_smul]]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  rw [hsp, span_herEigenvector_eq_span_herScaleVec hq, span_herScaleVec_topologicalClosure hq]

/-- Orthonormal Hilbert basis of `WeightedL2 (piHer_pos hq)` consisting of eigenvectors of
`herOp hq` with eigenvalues `(-q)^{-k}` (`k : ℕ`). -/
def herEigenbasis {q : ℝ} (hq : 1 < q) : HilbertBasis ℕ ℂ (WeightedL2 (piHer_pos hq)) :=
  HilbertBasis.mk (herEigenbasisVec_orthonormal hq) (herEigenbasisVec_dense_span hq).ge

@[simp, grind =]
theorem herEigenbasis_apply {q : ℝ} (hq : 1 < q) (k : ℕ) :
    herEigenbasis hq k = herEigenbasisVec hq k := by rw [herEigenbasis, HilbertBasis.coe_mk]

theorem herOp_apply_herEigenbasis {q : ℝ} (hq : 1 < q) (k : ℕ) :
    herOp hq (herEigenbasis hq k) = (((-q : ℝ) ^ (-(k : ℤ)) : ℝ) : ℂ) • herEigenbasis hq k := by
  rw [herEigenbasis_apply, herEigenbasisVec_apply_op]

/-- Hilbert–Schmidt, compactness, and point-spectrum theorems for `herOp hq`. -/
theorem isHilbertSchmidtOp_herOp {q : ℝ} (hq : 1 < q) : IsHilbertSchmidtOp (herOp hq) :=
  isHilbertSchmidtOp_of_eigenvectors (herEigenbasis hq) (herOp_apply_herEigenbasis hq)
    (hasSum_geom_q_inv_two hq).summable

theorem isHilbertSchmidtMarkov_transHer {q : ℝ} (hq : 1 < q) :
    IsHilbertSchmidtMarkov (piHer_pos hq) (transHer q) (transHer_isMarkovMatrix hq)
      (transHer_isReversible hq) :=
  ⟨transHer_isIrreducible hq, transHer_isAperiodicDiag hq, isHilbertSchmidtOp_herOp hq⟩

theorem herOp_hilbertSchmidtNorm_sq_eq {q : ℝ} (hq : 1 < q) :
    (herOp hq).hilbertSchmidtNorm ^ 2 = (1 - q ^ (-2 : ℤ))⁻¹ := by
  rw [sq_hilbertSchmidtNorm_eq_tsum_eigenvectors (herEigenbasis hq) (herOp_apply_herEigenbasis hq)
    (hasSum_geom_q_inv_two hq).summable, (hasSum_geom_q_inv_two hq).tsum_eq]

theorem herOp_isCompactOperator {q : ℝ} (hq : 1 < q) : IsCompactOperator (herOp hq) :=
  isCompactOperator_of_isHilbertSchmidt (isHilbertSchmidtOp_herOp hq)

theorem hasEigenvalue_herOp_iff {q : ℝ} (hq : 1 < q) (μ : ℂ) :
    HasEigenvalue (herOp hq : Module.End ℂ (WeightedL2 (piHer_pos hq))) μ ↔
      ∃ k : ℕ, μ = (((-q : ℝ) ^ (-(k : ℤ)) : ℝ) : ℂ) := by
  rw [hasEigenvalue_iff_mem_range_of_hilbertBasis (herOp_isSelfAdjoint hq) (herEigenbasis hq)
    (herOp_apply_herEigenbasis hq), Set.mem_range]
  exact exists_congr fun _ ↦ eq_comm

theorem pointSpectrum_herOp_eq {q : ℝ} (hq : 1 < q) :
    pointSpectrum (herOp hq) = {μ : ℂ | ∃ k : ℕ, μ = (((-q : ℝ) ^ (-(k : ℤ)) : ℝ) : ℂ)} := by
  ext μ; rw [mem_pointSpectrum_iff_hasEigenvalue, hasEigenvalue_herOp_iff, Set.mem_ofPred]

theorem mem_spectrum_herOp_iff_of_ne_zero {q : ℝ} (hq : 1 < q) {μ : ℂ} (hμ : μ ≠ 0) :
    μ ∈ spectrum ℂ (herOp hq) ↔ ∃ k : ℕ, μ = (((-q : ℝ) ^ (-(k : ℤ)) : ℝ) : ℂ) :=
  ((herOp_isCompactOperator hq).hasEigenvalue_iff_mem_spectrum hμ).symm.trans
    (hasEigenvalue_herOp_iff hq μ)

/-- **Section 4.5 Spectral Theorem** (`\label{thm:her_spec}`, lines 1214--1219 & 352):
for every `1 < q`, `P_her` (`herOp hq`) on `ℓ²(π_her)` is Hilbert–Schmidt (hence compact) with
Hilbert–Schmidt norm squared `(1 - q ^ (-2 : ℤ))⁻¹` and point spectrum `{(-q)^{-k} : k ≥ 0}`. -/
theorem thm_her_spec {q : ℝ} (hq : 1 < q) :
    IsHilbertSchmidtOp (herOp hq) ∧ IsCompactOperator (herOp hq) ∧
      (herOp hq).hilbertSchmidtNorm ^ 2 = (1 - q ^ (-2 : ℤ))⁻¹ ∧
      pointSpectrum (herOp hq) = {μ : ℂ | ∃ k : ℕ, μ = (((-q : ℝ) ^ (-(k : ℤ)) : ℝ) : ℂ)} ∧
      ∀ μ : ℂ, HasEigenvalue (herOp hq : Module.End ℂ (WeightedL2 (piHer_pos hq))) μ ↔
        ∃ k : ℕ, μ = (((-q : ℝ) ^ (-(k : ℤ)) : ℝ) : ℂ) :=
  ⟨isHilbertSchmidtOp_herOp hq, herOp_isCompactOperator hq, herOp_hilbertSchmidtNorm_sq_eq hq,
    pointSpectrum_herOp_eq hq, hasEigenvalue_herOp_iff hq⟩

end SpectralAnalysis

/-! ### Section 4: Moments, Dominant Eigenvector, and `cor:her_converg` (lines 1252--1279) -/

section ConvergenceRates

/-- The `k`-th `q`-power moment `∑' j : ℕ, piHer q j * q ^ (k * j)` of `piHer q`. -/
def herMoment (q : ℝ) (k : ℕ) : ℝ := ∑' j : ℕ, piHer q j * q ^ (k * j)

theorem herMoment_def (q : ℝ) (k : ℕ) :
    herMoment q k = ∑' j : ℕ, piHer q j * q ^ (k * j) := by rfl

/-- Summability of `j ↦ piHer q j * q ^ (k * j)` for `1 < q`. -/
theorem summable_piHer_mul_pow {q : ℝ} (hq : 1 < q) (k : ℕ) :
    Summable fun j : ℕ ↦ piHer q j * q ^ (k * j) := by
  refine (summable_of_weightedL2 (summable_piHer hq) (herScaleVec hq k)).norm.congr fun j ↦ ?_
  rw [herScaleVec_apply, norm_mul, Complex.norm_real, Real.norm_of_nonneg (piHer_pos hq j).le,
    norm_pow, norm_neg, Complex.norm_real, Real.norm_of_nonneg (zero_lt_one.trans hq).le]

theorem herMoment_zero {q : ℝ} (hq : 1 < q) : herMoment q 0 = 1 := by
  simpa [herMoment_def] using tsum_piHer hq

/-- Dominant `-q^{-1}`-eigenvector `ν = π_her ∘ (-q)` of `herOp hq` (line 1263). -/
def herLeadVec {q : ℝ} (hq : 1 < q) : WeightedL2 (piHer_pos hq) := herScaleVec hq 1

theorem herLeadVec_def {q : ℝ} (hq : 1 < q) : herLeadVec hq = herScaleVec hq 1 := by rfl

@[simp, grind =]
theorem herLeadVec_apply {q : ℝ} (hq : 1 < q) (j : ℕ) :
    herLeadVec hq j = (piHer q j : ℂ) * (-(q : ℂ)) ^ j := by
  rw [herLeadVec_def, herScaleVec_apply, one_mul]

private lemma herLeadVec_re {q : ℝ} (hq : 1 < q) (j : ℕ) :
    (herLeadVec hq j).re = piHer q j * (-q) ^ j := by
  rw [herLeadVec_apply, ← Complex.ofReal_neg, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
    Complex.ofReal_re]

theorem herLeadVec_eq_herEigenvector_one {q : ℝ} (hq : 1 < q) :
    herLeadVec hq = herEigenvector hq 1 := (herEigenvector_one hq).symm

theorem mem_eigenspace_herLeadVec {q : ℝ} (hq : 1 < q) :
    herLeadVec hq ∈
      eigenspace (herOp hq : Module.End ℂ (WeightedL2 (piHer_pos hq))) ((-q⁻¹ : ℝ) : ℂ) := by
  rw [herLeadVec_eq_herEigenvector_one,
    show ((-q⁻¹ : ℝ) : ℂ) = (((-q : ℝ) ^ (-(1 : ℕ) : ℤ) : ℝ) : ℂ) by
      rw [Nat.cast_one, zpow_neg_one, neg_inv]]
  exact (hasEigenvector_herEigenvector hq 1).1

theorem herLeadVec_ne_zero {q : ℝ} (hq : 1 < q) : herLeadVec hq ≠ 0 := by
  rw [herLeadVec_eq_herEigenvector_one]; exact herEigenvector_ne_zero hq 1

theorem eigenspace_herOp_neg_q_inv_one_eq_span {q : ℝ} (hq : 1 < q) :
    eigenspace (herOp hq : Module.End ℂ (WeightedL2 (piHer_pos hq))) ((-q⁻¹ : ℝ) : ℂ) =
      ℂ ∙ herLeadVec hq := by
  rw [show ((-q⁻¹ : ℝ) : ℂ) = (((-q : ℝ) ^ (-(1 : ℕ) : ℤ) : ℝ) : ℂ) by
    rw [Nat.cast_one, zpow_neg_one, neg_inv]]
  rw [eigenspace_herOp_eq_span hq 1, herLeadVec_eq_herEigenvector_one]

/-- Explicit `q^{-2}`-eigenvector `π_her - (q + 1)⁻¹ • (π_her ∘ q^2)` of `herOp hq` (line 1265). -/
def herSecondVec {q : ℝ} (hq : 1 < q) : WeightedL2 (piHer_pos hq) :=
  herScaleVec hq 0 - ((1 / (q + 1) : ℝ) : ℂ) • herScaleVec hq 2

theorem herSecondVec_def {q : ℝ} (hq : 1 < q) :
    herSecondVec hq = herScaleVec hq 0 - ((1 / (q + 1) : ℝ) : ℂ) • herScaleVec hq 2 := by rfl

theorem herSecondVec_apply {q : ℝ} (hq : 1 < q) (j : ℕ) :
    herSecondVec hq j = ((piHer q j * (1 - 1 / (q + 1) * q ^ (2 * j)) : ℝ) : ℂ) := by
  rw [herSecondVec_def, WeightedL2.sub_apply, WeightedL2.smul_apply, herScaleVec_apply,
    herScaleVec_apply, zero_mul, pow_zero, mul_one, pow_mul, neg_sq, ← pow_mul]
  push_cast; ring

theorem herSecondVec_eq_smul_herEigenvector_two {q : ℝ} (hq : 1 < q) :
    herSecondVec hq = -((1 / (q + 1) : ℝ) : ℂ) • herEigenvector hq 2 := by
  have hden : q + 1 ≠ 0 := by linarith
  rw [herEigenvector_def, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    herEigenCoeff_two_zero hq, herEigenCoeff_two_one, herEigenCoeff_self, Complex.ofReal_zero,
    zero_smul, add_zero, Complex.ofReal_one, one_smul, smul_add, smul_smul]
  have hc : -((1 / (q + 1) : ℝ) : ℂ) * ((-(q + 1) : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_neg, ← Complex.ofReal_mul]; norm_cast; field_simp [hden]
  rw [hc, one_smul, herSecondVec_def, sub_eq_add_neg, neg_smul]

theorem mem_eigenspace_herSecondVec {q : ℝ} (hq : 1 < q) :
    herSecondVec hq ∈
      eigenspace (herOp hq : Module.End ℂ (WeightedL2 (piHer_pos hq))) (q ^ (-2 : ℤ) : ℂ) := by
  have h2 : (q ^ (-2 : ℤ) : ℂ) = (((-q : ℝ) ^ (-(2 : ℕ) : ℤ) : ℝ) : ℂ) := by
    rw [Nat.cast_ofNat, zpow_neg, zpow_neg, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast,
      zpow_natCast, neg_sq, Complex.ofReal_inv, Complex.ofReal_pow]
  rw [herSecondVec_eq_smul_herEigenvector_two, h2]
  exact Submodule.smul_mem _ _ (hasEigenvector_herEigenvector hq 2).1

theorem herSecondVec_ne_zero {q : ℝ} (hq : 1 < q) : herSecondVec hq ≠ 0 := by
  rw [herSecondVec_eq_smul_herEigenvector_two]
  exact smul_ne_zero (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr (one_div_ne_zero (by linarith))))
    (herEigenvector_ne_zero hq 2)

/-- Exact second `q`-moment `herMoment q 2 = ∑' j, piHer q j * q ^ (2 * j) = q + 1` (line 1265).
-/
theorem herMoment_two {q : ℝ} (hq : 1 < q) : herMoment q 2 = q + 1 := by
  have hne : (1 : ℂ) ≠ (q ^ (-2 : ℤ) : ℂ) := fun h ↦ by
    have hre : (1 : ℝ) = q ^ (-2 : ℤ) := by exact_mod_cast h
    rw [zpow_neg, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast] at hre
    linarith [inv_lt_one_of_one_lt₀ (one_lt_pow₀ hq two_ne_zero)]
  have horth : ⟪herScaleVec hq 0, herSecondVec hq⟫_ℂ = 0 :=
    inner_eq_zero_of_mem_eigenspace_ne (herOp_isSelfAdjoint hq) hne
      (mem_eigenspace_iff.mpr (by
        change herOp hq (herScaleVec hq 0) = (1 : ℂ) • herScaleVec hq 0
        rw [one_smul]; exact herOp_herScaleVec_zero hq)) (mem_eigenspace_herSecondVec hq)
  have h00 : ⟪herScaleVec hq 0, herScaleVec hq 0⟫_ℂ = 1 := by
    rw [herScaleVec_zero, inner_self_eq_norm_sq_to_K, piVec_norm_eq_one _ (hasSum_piHer hq)]; simp
  have h02 : ⟪herScaleVec hq 0, herScaleVec hq 2⟫_ℂ = (herMoment q 2 : ℂ) := by
    rw [WeightedL2.inner_eq_tsum, herMoment_def,
      ← (Complex.hasSum_ofReal.mpr (summable_piHer_mul_pow hq 2).hasSum).tsum_eq]
    refine tsum_congr fun j ↦ ?_
    rw [herScaleVec_apply, herScaleVec_apply, zero_mul, pow_zero, mul_one, Complex.conj_ofReal,
      pow_mul, neg_sq, ← pow_mul]
    have hpi : (piHer q j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (piHer_ne_zero hq j)
    rw [mul_div_cancel_left₀ _ hpi, ← Complex.ofReal_pow, ← Complex.ofReal_mul]
  rw [herSecondVec_def, inner_sub_right, inner_smul_right, h00, h02, ← Complex.ofReal_mul,
    ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.ofReal_eq_zero] at horth
  field_simp [show q + 1 ≠ 0 by linarith] at horth; linarith

/-- Exact squared norm `‖herLeadVec hq‖ ^ 2 = q + 1` (line 1265). -/
theorem norm_sq_herLeadVec {q : ℝ} (hq : 1 < q) : ‖herLeadVec hq‖ ^ 2 = q + 1 := by
  rw [WeightedL2.norm_sq_eq_tsum]
  calc ∑' j : ℕ, ‖herLeadVec hq j‖ ^ 2 / piHer q j
      = ∑' j : ℕ, piHer q j * q ^ (2 * j) := tsum_congr fun j ↦ by
          rw [herLeadVec_apply, ← Complex.ofReal_neg, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
            Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow, ← pow_mul, mul_comm j 2, pow_mul,
            neg_sq, ← pow_mul, sq, mul_assoc, mul_div_cancel_left₀ _ (piHer_ne_zero hq j)]
    _ = q + 1 := herMoment_two hq

/-- Exact modified total variation norm `tvNorm (herLeadVec hq) = 2 * β(q) / α(q²)`
(lines 1266--1270). -/
theorem tvNorm_herLeadVec {q : ℝ} (hq : 1 < q) :
    tvNorm (herLeadVec hq) = 2 * betaQ q / alphaQ (q ^ 2) := by
  have hq0 : 0 < q := zero_lt_one.trans hq; have hq2 : 1 < q ^ 2 := one_lt_pow₀ hq two_ne_zero
  have hne : ((-q⁻¹ : ℝ) : ℂ) ≠ 1 := by
    rw [show ((-q⁻¹ : ℝ) : ℂ) = (((-q : ℝ) ^ (-(1 : ℕ) : ℤ) : ℝ) : ℂ) by
      rw [Nat.cast_one, zpow_neg_one, neg_inv]]; exact neg_zpow_ne_one hq one_ne_zero
  have hdot := dotOne_eq_zero_of_mem_eigenspace_ne_one (piHer_pos hq) (hasSum_piHer hq)
    (transHer_isMarkovMatrix hq) (transHer_isReversible hq) hne (mem_eigenspace_herLeadVec hq)
  have hwc := summable_of_weightedL2 (summable_piHer hq) (herLeadVec hq)
  have hsum_re : Summable fun j : ℕ ↦ (herLeadVec hq j).re := Complex.reCLM.summable hwc
  have h0_re : ∑' j : ℕ, (herLeadVec hq j).re = 0 := by
    have h0 := congrArg Complex.reCLM hdot
    rw [dotOne_def, Complex.reCLM.map_tsum hwc] at h0; simpa [Complex.reCLM_apply] using h0
  have heven_pos : ∀ j : ℕ, 0 ≤ (herLeadVec hq (2 * j)).re := fun j ↦ by
    rw [herLeadVec_re, pow_mul, neg_sq]
    exact mul_nonneg (piHer_pos hq _).le (pow_nonneg (sq_nonneg q) j)
  have hodd_neg : ∀ j : ℕ, (herLeadVec hq (2 * j + 1)).re ≤ 0 := fun j ↦ by
    rw [herLeadVec_re, pow_succ, pow_mul, neg_sq]
    exact mul_nonpos_of_nonneg_of_nonpos (piHer_pos hq _).le (mul_nonpos_of_nonneg_of_nonpos
      (pow_nonneg (sq_nonneg q) j) (by linarith))
  have hodd_val : ∀ j : ℕ, -(herLeadVec hq (2 * j + 1)).re =
      (betaQ q / alphaQ (q ^ 2)) * piAlt (q ^ 2) j := fun j ↦ by
    rw [herLeadVec_re, pow_succ, pow_mul, neg_sq, piHer_def, piAlt_def]
    have hpow : (q ^ 2) ^ (2 * j ^ 2 + j) * q ^ (2 * j + 1) = q ^ ((2 * j + 1) ^ 2) := by
      rw [← pow_mul, ← pow_add]; congr 1; ring
    rw [show (q ^ 2) ^ j = q ^ (2 * j) by rw [← pow_mul], ← hpow]
    field_simp [hq0.ne', etaFin_ne_zero hq2 (2 * j + 1), alphaQ_ne_zero hq2]; ring
  rw [tvNorm_def, show (fun j : ℕ ↦ ‖herLeadVec hq j‖) = fun j : ℕ ↦ |(herLeadVec hq j).re| by
      ext j; rw [herLeadVec_apply, ← Complex.ofReal_neg, ← Complex.ofReal_pow,
        ← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs, Complex.ofReal_re],
    tvNorm_re_of_tsum_zero hsum_re h0_re heven_pos hodd_neg,
    tsum_congr hodd_val, tsum_mul_left, tsum_piAlt hq2, mul_one]; ring

/-- Spectral projection of `δ₀` onto `V_{-q^{-1}}` for `herOp hq` and its TV norm
(lines 1274--1277). -/
theorem inner_herLeadVec_delta_zero {q : ℝ} (hq : 1 < q) :
    ⟪herLeadVec hq, delta (piHer_pos hq) 0⟫_ℂ = 1 := by
  rw [WeightedL2.inner_eq_tsum, tsum_eq_single 0]
  · simp only [delta_apply, ↓reduceIte, mul_one, herLeadVec_apply, pow_zero, Complex.conj_ofReal]
    exact div_self (Complex.ofReal_ne_zero.mpr (piHer_ne_zero hq 0))
  · intro i hi; simp [hi]

theorem proj_delta_zero_her {q : ℝ} (hq : 1 < q) :
    (eigenspace (herOp hq : Module.End ℂ (WeightedL2 (piHer_pos hq)))
        ((-q⁻¹ : ℝ) : ℂ)).starProjection (delta (piHer_pos hq) 0) =
      ((1 / (q + 1) : ℝ) : ℂ) • herLeadVec hq := by
  rw [starProjection_eigenspace_eq_smul_of_span (eigenspace_herOp_neg_q_inv_one_eq_span hq),
    inner_herLeadVec_delta_zero, norm_sq_herLeadVec, one_div]; simp

theorem tvNorm_proj_delta_zero_her {q : ℝ} (hq : 1 < q) :
    tvNorm ((eigenspace (herOp hq : Module.End ℂ (WeightedL2 (piHer_pos hq)))
        ((-q⁻¹ : ℝ) : ℂ)).starProjection (delta (piHer_pos hq) 0)) =
      2 * betaQ q / ((q + 1) * alphaQ (q ^ 2)) := by
  rw [proj_delta_zero_her, tvNorm_smul_weightedL2, Complex.norm_real,
    Real.norm_of_nonneg (by positivity), tvNorm_herLeadVec hq]
  field_simp [show q + 1 ≠ 0 by linarith]

/-- Sharp first-order total variation asymptotic for `transHer q` (`1 < q`). -/
theorem her_tv_convergence_le {q : ℝ} (hq : 1 < q) (n : ℕ) :
    |(∑' k : ℕ, |markovDist (transHer q) n k - piHer q k|) -
        (2 * betaQ q / ((q + 1) * alphaQ (q ^ 2))) * q ^ (-(n : ℤ))| ≤
      Real.sqrt ((betaQ q)⁻¹ - 1) * q ^ (-2 * (n : ℤ)) := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hhs : Summable fun k : ℕ ↦ ((-q : ℝ) ^ (-(k : ℤ))) ^ 2 :=
    (hasSum_geom_q_inv_two hq).summable.congr fun k ↦ by
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have h1 : (-q⁻¹ : ℝ) ≠ 1 := by linarith [inv_pos.mpr hq0]
  have hbound : ∀ k : ℕ, (-q : ℝ) ^ (-(k : ℤ)) ≠ 1 → (-q : ℝ) ^ (-(k : ℤ)) ≠ -q⁻¹ →
      |(-q : ℝ) ^ (-(k : ℤ))| ≤ q ^ (-2 : ℤ) := fun k hk0 hk1 ↦ by
    have : k ≠ 0 := fun h ↦ hk0 (by simp [h]); have : k ≠ 1 := fun h ↦ hk1 (by simp [h])
    rw [abs_zpow, abs_neg, abs_of_pos hq0]; exact zpow_le_zpow_right₀ hq.le (by omega)
  have hspec := abs_tvNorm_pow_sub_pi_sub_proj_le_of_hilbertBasis (piHer_pos hq) (hasSum_piHer hq)
    (transHer_isMarkovMatrix hq) (transHer_isReversible hq) (transHer_isIrreducible hq)
    (herEigenbasis hq) (fun k ↦ by simpa only [herOp_def] using herOp_apply_herEigenbasis hq k)
    hhs h1 (zpow_nonneg hq0.le (-2)) hbound (delta (piHer_pos hq) 0) n
  dsimp only at hspec
  have hproj := tvNorm_proj_delta_zero_her hq; rw [herOp_def] at hproj
  rwa [dotOne_delta, one_smul,
    tvNorm_markovOp_pow_delta_sub_piVec (piHer_pos hq) (summable_piHer hq)
      (transHer_isMarkovMatrix hq) (transHer_isReversible hq)
      (fun i j ↦ transHer_eq_zero_of_lt_succ q),
    hproj, abs_neg, abs_of_nonneg (inv_nonneg.mpr hq0.le), ← zpow_neg_one, delta_norm_sq,
    piHer_zero, norm_one, one_pow, ← zpow_natCast (q ^ (-1 : ℤ)) n, ← zpow_mul, neg_one_mul,
    ← zpow_natCast (q ^ (-2 : ℤ)) n, ← zpow_mul] at hspec

/-- Paper-constant total variation asymptotic for `transHer q` (`1 < q`). -/
theorem her_tv_convergence_lt {q : ℝ} (hq : 1 < q) (n : ℕ) :
    |(∑' k : ℕ, |markovDist (transHer q) n k - piHer q k|) -
        (2 * betaQ q / ((q + 1) * alphaQ (q ^ 2))) * q ^ (-(n : ℤ))| <
      Real.sqrt ((betaQ q)⁻¹ ^ 2 - 1) * q ^ (-2 * (n : ℤ)) :=
  (her_tv_convergence_le hq n).trans_lt
    (mul_lt_mul_of_pos_right (sqrt_inv_sub_one_lt_sq (betaQ_pos hq) (betaQ_lt_one hq))
      (zpow_pos (zero_lt_one.trans hq) _))

/-- Finite-field Hermitian matrix corank asymptotics: for any
involutive non-identity automorphism `σ` of a finite field `E`, with fixed subfield
`K = RingHom.eqLocus σ.toRingHom (RingHom.id E)` of size `q = Nat.card K`. -/
theorem cor_her_converg_le (n : ℕ) {E : Type*} [Field E] [Finite E] (σ : E ≃+* E)
    (hσ : Function.Involutive σ) (hne : σ ≠ RingEquiv.refl E) :
    let q : ℝ := (Nat.card (RingHom.eqLocus σ.toRingHom (RingHom.id E)) : ℝ)
    |(∑' k : ℕ, |herCorankProb n k σ - piHer q k|) -
        (2 * betaQ q / ((q + 1) * alphaQ (q ^ 2))) * q ^ (-(n : ℤ))| ≤
      Real.sqrt ((betaQ q)⁻¹ - 1) * q ^ (-2 * (n : ℤ)) := by
  intro q
  have hq1 : 1 < q := by
    let _ : Finite (RingHom.eqLocus σ.toRingHom (RingHom.id E)) := Subtype.finite
    exact Nat.one_lt_cast.mpr Finite.one_lt_card
  simpa only [q, gerth_her_corank n _ σ hσ hne] using her_tv_convergence_le hq1 n

theorem cor_her_converg (n : ℕ) {E : Type*} [Field E] [Finite E] (σ : E ≃+* E)
    (hσ : Function.Involutive σ) (hne : σ ≠ RingEquiv.refl E) :
    let q : ℝ := (Nat.card (RingHom.eqLocus σ.toRingHom (RingHom.id E)) : ℝ)
    |(∑' k : ℕ, |herCorankProb n k σ - piHer q k|) -
        (2 * betaQ q / ((q + 1) * alphaQ (q ^ 2))) * q ^ (-(n : ℤ))| <
      Real.sqrt ((betaQ q)⁻¹ ^ 2 - 1) * q ^ (-2 * (n : ℤ)) := by
  intro q
  have hq1 : 1 < q := by
    let _ : Finite (RingHom.eqLocus σ.toRingHom (RingHom.id E)) := Subtype.finite
    exact Nat.one_lt_cast.mpr Finite.one_lt_card
  simpa only [q, gerth_her_corank n _ σ hσ hne] using her_tv_convergence_lt hq1 n

/-- Sharp and paper-constant Hermitian corank asymptotics instantiated on the explicit
odd-characteristic quadratic extension `E = F(θ)` with `θ ∉ F` and `θ ^ 2 ∈ F`
(`\label{cor:her_converg}`, lines 1189--1258). -/
theorem cor_her_converg_of_quadExt_le (n : ℕ) {F E : Type*} [Field F] [Fintype F]
    [Field E] [Finite E] [Algebra F E] (h2 : (2 : F) ≠ 0) (hfin : Module.finrank F E = 2)
    (θ : E) (hθ_not : θ ∉ Set.range (algebraMap F E))
    (hθ_sq : θ ^ 2 ∈ Set.range (algebraMap F E)) :
    let q : ℝ := (Fintype.card F : ℝ)
    |(∑' k : ℕ, |herCorankProb n k (quadExtConjRingEquiv hfin θ hθ_not hθ_sq) - piHer q k|) -
        (2 * betaQ q / ((q + 1) * alphaQ (q ^ 2))) * q ^ (-(n : ℤ))| ≤
      Real.sqrt ((betaQ q)⁻¹ - 1) * q ^ (-2 * (n : ℤ)) := by
  intro q; have hq1 : 1 < q := Nat.one_lt_cast.mpr Fintype.one_lt_card
  simpa only [q, gerth_her_corank_of_quadExt n _ h2 hfin θ hθ_not hθ_sq] using
    her_tv_convergence_le hq1 n

theorem cor_her_converg_of_quadExt (n : ℕ) {F E : Type*} [Field F] [Fintype F]
    [Field E] [Finite E] [Algebra F E] (h2 : (2 : F) ≠ 0) (hfin : Module.finrank F E = 2)
    (θ : E) (hθ_not : θ ∉ Set.range (algebraMap F E))
    (hθ_sq : θ ^ 2 ∈ Set.range (algebraMap F E)) :
    let q : ℝ := (Fintype.card F : ℝ)
    |(∑' k : ℕ, |herCorankProb n k (quadExtConjRingEquiv hfin θ hθ_not hθ_sq) - piHer q k|) -
        (2 * betaQ q / ((q + 1) * alphaQ (q ^ 2))) * q ^ (-(n : ℤ))| <
      Real.sqrt ((betaQ q)⁻¹ ^ 2 - 1) * q ^ (-2 * (n : ℤ)) := by
  intro q; have hq1 : 1 < q := Nat.one_lt_cast.mpr Fintype.one_lt_card
  simpa only [q, gerth_her_corank_of_quadExt n _ h2 hfin θ hθ_not hθ_sq] using
    her_tv_convergence_lt hq1 n

end ConvergenceRates

end

end Papers.arxiv_2308_02232
