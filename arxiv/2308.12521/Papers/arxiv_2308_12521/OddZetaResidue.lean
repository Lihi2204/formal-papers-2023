module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yayun Wu, "The generalized Bernoulli
   numbers and its relation with the Riemann zeta function at odd-integer arguments",
   arXiv:2308.12521, https://arxiv.org/abs/2308.12521. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Harmonic.OddHarmonic
public import Papers.arxiv_2308_12521.IndentedContour
public import Papers.arxiv_2308_12521.LinearSystemLogistic

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.Contour.Residue.Basic

/-!
# Residue Computation, Lemma 3.1, Corollary 3.1, and Partial-Fraction Contour Identities

This module evaluates the residues of the integrands $1 / (z (e^{\pm z} + 1)^l)$ at the
upper-half-plane imaginary poles $z_k = (2k + 1)\pi i$ ($k \ge 0$), establishes Lemma 3.1
(existence and uniqueness of the rational weights $w_l$) and Corollary 3.1, and derives
Equation (22) and Equations (2)--(3) of Lemma 2.1.

## Main definitions

* `Papers.arxiv_2308_12521.polePt` — the imaginary pole $(2k + 1)\pi i$ ($k \in \mathbb{N}$).
* `Papers.arxiv_2308_12521.poleFinset` — the finite set of poles `polePt k` for $k < n$.

## Main results

* `differentiableOn_inv_mul_exp_add_one_pow`, `differentiableOn_inv_mul_exp_neg_add_one_pow`,
  `continuousOn_inv_mul_exp_add_one_pow`, `continuousOn_inv_mul_exp_neg_add_one_pow`,
  `meromorphicAt_inv_mul_exp_add_one_pow`, and `meromorphicAt_inv_mul_exp_neg_add_one_pow` —
  holomorphicity, boundary continuity, and meromorphy on `indentedDomain (2 * n * π) ε`.
* `iteratedDeriv_dslope_exp_inv_pow_zero` — Taylor derivatives of $(x / (e^x - 1))^l$ at $0$
  equal $B_n^{(l)}$.
* `exp_add_one_inv_pow_shift`, `exp_neg_add_one_inv_pow_shift`,
  `residue_inv_mul_exp_add_one_pow`, and `residue_inv_mul_exp_neg_add_one_pow` — Equations
  (16)--(21) and the residue formulas at `polePt k`.
* `contour_sum_wCoeff_eq_oddHarmonic`, `lemma_3_1_wCoeff_eq`, `lemma_3_1_existsUnique`, and
  `corollary_3_1` — Lemma 3.1 (existence and uniqueness) and Corollary 3.1.
* `sum_wStd_residue_exp_neg`, `eq_22_contour`, `lemma_2_1_eq_3`, and `lemma_2_1_eq_2` —
  Equation (22) and Equations (2)--(3) of Lemma 2.1.

## Source correspondence

Formalizes
`Generalized_Bernoulli_numbers_and__Riemann_zeta_function.tex`
(`arXiv:2308.12521`):

* Section 2, Lemma 2.1, Equations (2)--(3): `lemma_2_1_eq_3`, `lemma_2_1_eq_2`.
* Section 3.1, Lemma 3.1 and Corollary 3.1: `lemma_3_1_wCoeff_eq`, `lemma_3_1_existsUnique`,
  `corollary_3_1`.
* Section 3.2, Equations (16)--(22): `exp_add_one_inv_pow_shift`,
  `exp_neg_add_one_inv_pow_shift`, `residue_inv_mul_exp_add_one_pow`,
  `residue_inv_mul_exp_neg_add_one_pow`, `sum_wStd_residue_exp_neg`, `eq_22_contour`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2308_12521

open Complex Filter Finset MeasureTheory Metric Set Topology
open scoped Interval

/-! ### 1. Poles and holomorphicity on `indentedDomain` -/

section PolesAndHolomorphicity

/-- The $k$-th imaginary pole $z_k = (2k + 1)\pi i$ ($0$-indexed $k \in \mathbb{N}$). -/
def polePt (k : ℕ) : ℂ := ((2 * (k : ℝ) + 1) * Real.pi : ℝ) * Complex.I

/-- Characteristic definition of `polePt`. -/
theorem polePt_def (k : ℕ) :
    polePt k = ((2 * (k : ℝ) + 1) * Real.pi : ℝ) * Complex.I := by rfl

/-- Real part of `polePt k`. -/
@[simp]
theorem polePt_re (k : ℕ) : (polePt k).re = 0 := by
  rw [polePt_def, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im]; ring

/-- Imaginary part of `polePt k`. -/
@[simp]
theorem polePt_im (k : ℕ) : (polePt k).im = (2 * (k : ℝ) + 1) * Real.pi := by
  rw [polePt_def, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im]; ring

/-- Each imaginary pole `polePt k` is nonzero. -/
theorem polePt_ne_zero (k : ℕ) : polePt k ≠ 0 := by
  intro h
  have him := congrArg Complex.im h
  rw [polePt_im, Complex.zero_im] at him
  have hpos : 0 < (2 * (k : ℝ) + 1) * Real.pi := by positivity [Real.pi_pos]
  linarith

/-- The pole map `polePt` is injective. -/
theorem polePt_injective : Function.Injective polePt := by
  intro k₁ k₂ h
  have him := congrArg Complex.im h
  rw [polePt_im, polePt_im] at him
  have h1 : 2 * (k₁ : ℝ) + 1 = 2 * (k₂ : ℝ) + 1 := mul_right_cancel₀ Real.pi_ne_zero him
  exact Nat.cast_injective (by linarith : (k₁ : ℝ) = (k₂ : ℝ))

/-- Exponential value $e^{z_k} = -1$ at each pole `polePt k`. -/
theorem exp_polePt_eq_neg_one (k : ℕ) : Complex.exp (polePt k) = -1 := by
  rw [polePt_def, show (((2 * (k : ℝ) + 1) * Real.pi : ℝ) : ℂ) * Complex.I =
      (k : ℕ) * (2 * (Real.pi : ℂ) * Complex.I) + (Real.pi : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, Complex.exp_pi_mul_I, one_mul]

/-- Exponential value $e^{-z_k} = -1$ at each pole `polePt k`. -/
theorem exp_neg_polePt_eq_neg_one (k : ℕ) : Complex.exp (-polePt k) = -1 := by
  rw [Complex.exp_neg, exp_polePt_eq_neg_one]; norm_num

/-- The finite set of poles `{polePt 0, ..., polePt (n - 1)}` inside the upper rectangle. -/
def poleFinset (n : ℕ) : Finset ℂ := (Finset.range n).image polePt

/-- Characteristic definition of `poleFinset`. -/
theorem poleFinset_def (n : ℕ) : poleFinset n = (Finset.range n).image polePt := by rfl

/-- Membership characterization for `poleFinset`. -/
@[simp]
theorem mem_poleFinset_iff {n : ℕ} {z : ℂ} :
    z ∈ poleFinset n ↔ ∃ k < n, polePt k = z := by
  rw [poleFinset_def, Finset.mem_image]
  exact ⟨fun ⟨k, hk, h⟩ ↦ ⟨k, Finset.mem_range.mp hk, h⟩,
    fun ⟨k, hk, h⟩ ↦ ⟨k, Finset.mem_range.mpr hk, h⟩⟩

/-- All poles in `poleFinset n` lie inside the open rectangle `(-2nπ, 2nπ) × (ε, 2nπ)`. -/
theorem poleFinset_subset_openRect {n : ℕ} {ε : ℝ} (hε : 0 < ε) (hεpi : ε < Real.pi) :
    (poleFinset n : Set ℂ) ⊆
      Set.Ioo (-(2 * (n : ℝ) * Real.pi)) (2 * (n : ℝ) * Real.pi) ×ℂ
        Set.Ioo ε (2 * (n : ℝ) * Real.pi) := by
  intro z hz
  rw [Finset.mem_coe, mem_poleFinset_iff] at hz
  obtain ⟨k, hkn, rfl⟩ := hz
  rw [Complex.mem_reProdIm, Set.mem_Ioo, Set.mem_Ioo, polePt_re, polePt_im]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hkn
  have hk_lt : (2 * (k : ℝ) + 1) < 2 * (n : ℝ) := by exact_mod_cast (by omega : 2 * k + 1 < 2 * n)
  have hk_ge : (1 : ℝ) ≤ 2 * (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  refine ⟨⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩,
    ⟨lt_of_lt_of_le hεpi (le_mul_of_one_le_left Real.pi_pos.le hk_ge),
      mul_lt_mul_of_pos_right hk_lt Real.pi_pos⟩⟩

/-- Zeros of $e^z + 1$ are precisely odd integer multiples of $\pi i$. -/
theorem exp_add_one_eq_zero_iff {z : ℂ} :
    Complex.exp z + 1 = 0 ↔ ∃ k : ℤ, z = ((2 * (k : ℝ) + 1) * Real.pi : ℝ) * Complex.I := by
  have h1 : Complex.exp z + 1 = 0 ↔ Complex.exp (z - (Real.pi : ℂ) * Complex.I) = 1 := by
    rw [Complex.exp_sub, Complex.exp_pi_mul_I, div_neg, div_one]
    exact ⟨fun h ↦ by linear_combination -h, fun h ↦ by linear_combination -h⟩
  rw [h1, Complex.exp_eq_one_iff]
  constructor <;> rintro ⟨k, hk⟩ <;> refine ⟨k, ?_⟩
  · rw [eq_add_of_sub_eq hk]; push_cast; ring
  · rw [hk]; push_cast; ring

/-- Equivalence of $e^{-z} + 1 = 0$ and $e^z + 1 = 0$. -/
theorem exp_neg_add_one_eq_zero_iff {z : ℂ} :
    Complex.exp (-z) + 1 = 0 ↔ Complex.exp z + 1 = 0 := by
  rw [Complex.exp_neg]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hinv : (Complex.exp z)⁻¹ = -1 := eq_neg_of_add_eq_zero_left h
    have hexp : Complex.exp z = -1 := by simpa using congrArg Inv.inv hinv
    linear_combination hexp
  · rw [eq_neg_of_add_eq_zero_left h]; norm_num

/-- Nonvanishing of $e^z + 1$ on `indentedDomain (2nπ) ε \ poleFinset n`. -/
theorem exp_add_one_ne_zero_of_mem_indentedDomain_sdiff {n : ℕ} {ε : ℝ} {z : ℂ}
    (hz : z ∈ indentedDomain (2 * (n : ℝ) * Real.pi) ε \ (poleFinset n : Set ℂ)) :
    Complex.exp z + 1 ≠ 0 := by
  intro hexp
  obtain ⟨k, rfl⟩ := exp_add_one_eq_zero_iff.mp hexp
  rw [Set.mem_sdiff, mem_indentedDomain_iff, Finset.mem_coe, mem_poleFinset_iff] at hz
  have him_gt : -1 < (2 * (k : ℝ) + 1) * Real.pi := by simpa using hz.1.1.2.1
  have him_lt : (2 * (k : ℝ) + 1) * Real.pi < 2 * (n : ℝ) * Real.pi + 1 := by
    simpa using hz.1.1.2.2
  have hpi2 : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
  have hk_nonneg : 0 ≤ k := by
    by_contra hk_neg
    have hk_le : (2 * (k : ℝ) + 1) ≤ -1 := by exact_mod_cast (by omega : 2 * k + 1 ≤ -1)
    have hmul : (2 * (k : ℝ) + 1) * Real.pi ≤ -Real.pi := by nlinarith [Real.pi_pos]
    linarith
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hk_nonneg
  simp only [Int.cast_natCast] at him_lt
  have hm_lt : m < n := by
    by_contra hnm
    have hle : 2 * (n : ℝ) + 1 ≤ 2 * (m : ℝ) + 1 := by
      exact_mod_cast (by omega : 2 * n + 1 ≤ 2 * m + 1)
    have hmul : (2 * (n : ℝ) + 1) * Real.pi ≤ (2 * (m : ℝ) + 1) * Real.pi :=
      mul_le_mul_of_nonneg_right hle Real.pi_pos.le
    have hexpand : (2 * (n : ℝ) + 1) * Real.pi = 2 * (n : ℝ) * Real.pi + Real.pi := by ring
    linarith
  apply hz.2; refine ⟨m, hm_lt, ?_⟩; rw [polePt_def]; simp

private lemma eps_lt_two_mul_pi {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hεpi : ε < Real.pi) :
    ε < 2 * (n : ℝ) * Real.pi := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  nlinarith [Real.pi_pos]

/-- Nonvanishing of $e^z + 1$ along the boundary of the indented contour. -/
theorem exp_add_one_ne_zero_of_mem_indentedRectBoundary {n : ℕ} (hn : 1 ≤ n) {ε : ℝ}
    (hε : 0 < ε) (hεpi : ε < Real.pi) {z : ℂ}
    (hz : z ∈ indentedRectBoundary (2 * (n : ℝ) * Real.pi) ε '' Set.Icc 0 4) :
    Complex.exp z + 1 ≠ 0 := by
  obtain ⟨t, ht, rfl⟩ := hz
  exact exp_add_one_ne_zero_of_mem_indentedDomain_sdiff
    ⟨indentedRectBoundary_mem_indentedDomain hε (eps_lt_two_mul_pi hn hεpi) ht,
      fun hmem ↦ indentedRectBoundary_notMem_openRect hε ht
        (poleFinset_subset_openRect hε hεpi hmem)⟩

/-- Points in `indentedDomain R ε` are nonzero when $0 < \varepsilon$. -/
theorem ne_zero_of_mem_indentedDomain {R ε : ℝ} (hε : 0 < ε) {z : ℂ}
    (hz : z ∈ indentedDomain R ε) : z ≠ 0 := by
  rw [mem_indentedDomain_iff] at hz
  intro h0; rw [h0, norm_zero] at hz; linarith

/-- Holomorphicity of $z \mapsto 1 / (z (e^z + 1)^l)$ away from `poleFinset n`. -/
theorem differentiableOn_inv_mul_exp_add_one_pow {n : ℕ} {ε : ℝ} (hε : 0 < ε) (l : ℕ) :
    DifferentiableOn ℂ (fun z ↦ 1 / (z * (Complex.exp z + 1) ^ l))
      (indentedDomain (2 * (n : ℝ) * Real.pi) ε \ (poleFinset n : Set ℂ)) := by
  intro z hz
  have hden : z * (Complex.exp z + 1) ^ l ≠ 0 :=
    mul_ne_zero (ne_zero_of_mem_indentedDomain hε hz.1)
      (pow_ne_zero l (exp_add_one_ne_zero_of_mem_indentedDomain_sdiff hz))
  exact (by fun_prop (disch := exact hden) :
    DifferentiableAt ℂ (fun w : ℂ ↦ 1 / (w * (Complex.exp w + 1) ^ l)) z).differentiableWithinAt

/-- Holomorphicity of $z \mapsto 1 / (z (e^{-z} + 1)^l)$ away from `poleFinset n`. -/
theorem differentiableOn_inv_mul_exp_neg_add_one_pow {n : ℕ} {ε : ℝ} (hε : 0 < ε) (l : ℕ) :
    DifferentiableOn ℂ (fun z ↦ 1 / (z * (Complex.exp (-z) + 1) ^ l))
      (indentedDomain (2 * (n : ℝ) * Real.pi) ε \ (poleFinset n : Set ℂ)) := by
  intro z hz
  have hexp0 : Complex.exp (-z) + 1 ≠ 0 := by
    rw [ne_eq, exp_neg_add_one_eq_zero_iff]
    exact exp_add_one_ne_zero_of_mem_indentedDomain_sdiff hz
  have hden : z * (Complex.exp (-z) + 1) ^ l ≠ 0 :=
    mul_ne_zero (ne_zero_of_mem_indentedDomain hε hz.1) (pow_ne_zero l hexp0)
  exact (by fun_prop (disch := exact hden) :
    DifferentiableAt ℂ (fun w : ℂ ↦ 1 / (w * (Complex.exp (-w) + 1) ^ l))
      z).differentiableWithinAt

/-- Boundary continuity of $z \mapsto 1 / (z (e^z + 1)^l)$ along the indented contour. -/
theorem continuousOn_inv_mul_exp_add_one_pow {n : ℕ} (hn : 1 ≤ n) {ε : ℝ}
    (hε : 0 < ε) (hεpi : ε < Real.pi) (l : ℕ) :
    ContinuousOn (fun z ↦ 1 / (z * (Complex.exp z + 1) ^ l))
      (indentedRectBoundary (2 * (n : ℝ) * Real.pi) ε '' Set.Icc 0 4) := by
  rintro z ⟨t, ht, rfl⟩
  have hden : indentedRectBoundary (2 * (n : ℝ) * Real.pi) ε t *
      (Complex.exp (indentedRectBoundary (2 * (n : ℝ) * Real.pi) ε t) + 1) ^ l ≠ 0 :=
    mul_ne_zero
      (ne_zero_of_mem_indentedDomain hε
        (indentedRectBoundary_mem_indentedDomain hε (eps_lt_two_mul_pi hn hεpi) ht))
      (pow_ne_zero l (exp_add_one_ne_zero_of_mem_indentedRectBoundary hn hε hεpi ⟨t, ht, rfl⟩))
  exact (by fun_prop (disch := exact hden) :
    ContinuousAt (fun w : ℂ ↦ 1 / (w * (Complex.exp w + 1) ^ l)) _).continuousWithinAt

/-- Boundary continuity of $z \mapsto 1 / (z (e^{-z} + 1)^l)$ along the indented contour. -/
theorem continuousOn_inv_mul_exp_neg_add_one_pow {n : ℕ} (hn : 1 ≤ n) {ε : ℝ}
    (hε : 0 < ε) (hεpi : ε < Real.pi) (l : ℕ) :
    ContinuousOn (fun z ↦ 1 / (z * (Complex.exp (-z) + 1) ^ l))
      (indentedRectBoundary (2 * (n : ℝ) * Real.pi) ε '' Set.Icc 0 4) := by
  rintro z ⟨t, ht, rfl⟩
  have hexp0 : Complex.exp (-indentedRectBoundary (2 * (n : ℝ) * Real.pi) ε t) + 1 ≠ 0 := by
    rw [ne_eq, exp_neg_add_one_eq_zero_iff]
    exact exp_add_one_ne_zero_of_mem_indentedRectBoundary hn hε hεpi ⟨t, ht, rfl⟩
  have hden : indentedRectBoundary (2 * (n : ℝ) * Real.pi) ε t *
      (Complex.exp (-indentedRectBoundary (2 * (n : ℝ) * Real.pi) ε t) + 1) ^ l ≠ 0 :=
    mul_ne_zero
      (ne_zero_of_mem_indentedDomain hε
        (indentedRectBoundary_mem_indentedDomain hε (eps_lt_two_mul_pi hn hεpi) ht))
      (pow_ne_zero l hexp0)
  exact (by fun_prop (disch := exact hden) :
    ContinuousAt (fun w : ℂ ↦ 1 / (w * (Complex.exp (-w) + 1) ^ l)) _).continuousWithinAt

/-- Meromorphy of $z \mapsto 1 / (z (e^z + 1)^l)$ at every complex point. -/
theorem meromorphicAt_inv_mul_exp_add_one_pow (l : ℕ) (s : ℂ) :
    MeromorphicAt (fun z ↦ 1 / (z * (Complex.exp z + 1) ^ l)) s := by fun_prop

/-- Meromorphy of $z \mapsto 1 / (z (e^{-z} + 1)^l)$ at every complex point. -/
theorem meromorphicAt_inv_mul_exp_neg_add_one_pow (l : ℕ) (s : ℂ) :
    MeromorphicAt (fun z ↦ 1 / (z * (Complex.exp (-z) + 1) ^ l)) s := by fun_prop

end PolesAndHolomorphicity

/-! ### 2. Bernoulli–`dslope` Taylor match, shifts (16)–(21), and residues -/

section BernoulliDslopeAndResidues

private lemma analyticAt_dslope_exp (z : ℂ) : AnalyticAt ℂ (dslope Complex.exp 0) z :=
  (by fun_prop : AnalyticAt ℂ Complex.exp z).dslope 0

private lemma dslope_exp_zero : dslope Complex.exp 0 0 = 1 := by
  rw [dslope_same, Complex.deriv_exp, Complex.exp_zero]

private lemma mul_dslope_exp_eq (x : ℂ) : x * dslope Complex.exp 0 x = Complex.exp x - 1 := by
  simpa [sub_zero, smul_eq_mul, Complex.exp_zero] using sub_smul_dslope Complex.exp 0 x

private lemma iteratedDeriv_exp_eq (m : ℕ) : iteratedDeriv m Complex.exp = Complex.exp := by
  induction m with
  | zero => simp
  | succ m ih => ext z; rw [iteratedDeriv_succ, ih, Complex.deriv_exp]

private lemma iteratedDeriv_exp_const_mul_eq (c : ℂ) (m : ℕ) (z : ℂ) :
    iteratedDeriv m (fun x : ℂ ↦ Complex.exp (c * x)) z = c ^ m * Complex.exp (c * z) := by
  induction m generalizing z with
  | zero => simp
  | succ m ih =>
    rw [iteratedDeriv_succ, show iteratedDeriv m (fun x : ℂ ↦ Complex.exp (c * x)) =
      fun x : ℂ ↦ c ^ m * Complex.exp (c * x) from funext ih]
    have hd1 : HasDerivAt (fun x : ℂ ↦ c * x) c z := by simpa using (hasDerivAt_id z).const_mul c
    have hd : HasDerivAt (fun x : ℂ ↦ c ^ m * Complex.exp (c * x))
        (c ^ m * (Complex.exp (c * z) * c)) z :=
      ((Complex.hasDerivAt_exp (c * z)).comp z hd1).const_mul (c ^ m)
    rw [hd.deriv, pow_succ]; ring

private lemma iteratedDeriv_inv_of_ne_zero (n : ℕ) {z₀ : ℂ} (hz₀ : z₀ ≠ 0) :
    iteratedDeriv n (fun z : ℂ ↦ z⁻¹) z₀ = (-1 : ℂ) ^ n * (n.factorial : ℂ) / z₀ ^ (n + 1) := by
  induction n generalizing z₀ with
  | zero => simp
  | succ n ih =>
    have hnhds : iteratedDeriv n (fun z : ℂ ↦ z⁻¹) =ᶠ[𝓝 z₀]
        fun z : ℂ ↦ (-1 : ℂ) ^ n * (n.factorial : ℂ) / z ^ (n + 1) := by
      filter_upwards [isOpen_ne.mem_nhds hz₀] with z hz; exact ih hz
    rw [iteratedDeriv_succ, hnhds.deriv_eq]
    have hd_inv : HasDerivAt
        (fun z : ℂ ↦ ((-1 : ℂ) ^ n * (n.factorial : ℂ)) * (z ^ (n + 1))⁻¹)
        (((-1 : ℂ) ^ n * (n.factorial : ℂ)) * (-(((n + 1 : ℕ) : ℂ) * z₀ ^ n) /
          (z₀ ^ (n + 1)) ^ 2)) z₀ :=
      ((hasDerivAt_pow (n + 1) z₀).inv (pow_ne_zero (n + 1) hz₀)).const_mul
        ((-1 : ℂ) ^ n * (n.factorial : ℂ))
    have hfun : (fun z : ℂ ↦ (-1 : ℂ) ^ n * (n.factorial : ℂ) / z ^ (n + 1)) =
        fun z : ℂ ↦ ((-1 : ℂ) ^ n * (n.factorial : ℂ)) * (z ^ (n + 1))⁻¹ :=
      funext fun _ ↦ div_eq_mul_inv _ _
    rw [hfun, hd_inv.deriv, Nat.factorial_succ, pow_succ]
    push_cast; field_simp [hz₀]; ring

private lemma iteratedDeriv_dslope_exp_zero (k : ℕ) :
    iteratedDeriv k (dslope Complex.exp 0) 0 = 1 / ((k + 1 : ℕ) : ℂ) := by
  have han_id : AnalyticAt ℂ (fun x : ℂ ↦ x) 0 := analyticAt_id
  have han_E : AnalyticAt ℂ (dslope Complex.exp 0) 0 := analyticAt_dslope_exp 0
  have hder := congrArg (fun f : ℂ → ℂ ↦ iteratedDeriv (k + 1) f 0) (funext mul_dslope_exp_eq)
  have hrhs : iteratedDeriv (k + 1) (fun x : ℂ ↦ Complex.exp x - 1) 0 = 1 := by
    have han_exp : AnalyticAt ℂ Complex.exp 0 := by fun_prop
    change iteratedDeriv (k + 1) (Complex.exp - fun _ ↦ (1 : ℂ)) 0 = 1
    rw [iteratedDeriv_sub han_exp.contDiffAt analyticAt_const.contDiffAt, iteratedDeriv_const,
      ite_eq_right (Nat.succ_ne_zero k), sub_zero, iteratedDeriv_exp_eq, Complex.exp_zero]
  have hlhs : iteratedDeriv (k + 1) (fun x : ℂ ↦ x * dslope Complex.exp 0 x) 0 =
      ((k + 1 : ℕ) : ℂ) * iteratedDeriv k (dslope Complex.exp 0) 0 := by
    change iteratedDeriv (k + 1) ((fun x : ℂ ↦ x) * dslope Complex.exp 0) 0 = _
    rw [iteratedDeriv_mul han_id.contDiffAt han_E.contDiffAt]
    simp_rw [iteratedDeriv_fun_id_zero]
    rw [Finset.sum_eq_single 1]
    · simp
    · intro i _ hi; rw [ite_eq_right hi, mul_zero, zero_mul]
    · intro h1; exfalso; exact h1 (Finset.mem_range.mpr (by omega))
  rw [hlhs, hrhs] at hder
  exact eq_div_of_mul_eq (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k))
    (by rw [mul_comm]; exact hder)

/-- The $n$-th derivative of $(dslope\;\exp\;0)^{-1}$ at $0$ equals `bernoulli n`. -/
theorem iteratedDeriv_dslope_exp_inv_zero (n : ℕ) :
    iteratedDeriv n (fun x ↦ (dslope Complex.exp 0 x)⁻¹) 0 = (bernoulli n : ℂ) := by
  let E : ℂ → ℂ := dslope Complex.exp 0
  let B : ℂ → ℂ := fun x ↦ (E x)⁻¹
  have han_E : AnalyticAt ℂ E 0 := analyticAt_dslope_exp 0
  have hE0 : E 0 = 1 := dslope_exp_zero
  have han_B : AnalyticAt ℂ B 0 := han_E.inv (by rw [hE0]; exact one_ne_zero)
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => change B 0 = (bernoulli 0 : ℂ); simp [B, hE0, bernoulli_zero]
    | succ m =>
      have hne : ∀ᶠ x in 𝓝 (0 : ℂ), E x ≠ 0 :=
        han_E.continuousAt.eventually_ne (by rw [hE0]; exact one_ne_zero)
      have hprod1 : (B * E) =ᶠ[𝓝 (0 : ℂ)] fun _ ↦ (1 : ℂ) := by
        filter_upwards [hne] with x hx; simp [B, inv_mul_cancel₀ hx]
      have hder_zero : iteratedDeriv (m + 1) (B * E) 0 = 0 := by
        rw [hprod1.iteratedDeriv_eq, iteratedDeriv_const, ite_eq_right (Nat.succ_ne_zero m)]
      rw [iteratedDeriv_mul han_B.contDiffAt han_E.contDiffAt] at hder_zero
      have h0 : ∑ i ∈ Finset.range (m + 2), ((m + 2 : ℕ) : ℂ) *
          ((((m + 1).choose i : ℕ) : ℂ) * iteratedDeriv i B 0 *
            iteratedDeriv (m + 1 - i) E 0) = 0 := by
        have h0' := congrArg (((m + 2 : ℕ) : ℂ) * ·) hder_zero
        rwa [mul_zero, Finset.mul_sum] at h0'
      have hscaled : ∑ i ∈ Finset.range (m + 2),
          (((m + 2).choose i : ℕ) : ℂ) * iteratedDeriv i B 0 = 0 := by
        refine (Finset.sum_congr rfl fun i hi ↦ ?_).trans h0
        have him : i ≤ m + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [iteratedDeriv_dslope_exp_zero (m + 1 - i)]
        have hch : (m + 1).choose i * (m + 2) = (m + 2).choose i * (m + 1 - i + 1) := by
          have h := Nat.choose_mul_succ_eq (m + 1) i
          rwa [show m + 1 + 1 = m + 2 by omega, show m + 2 - i = m + 1 - i + 1 by omega] at h
        have hchC : (((m + 1).choose i : ℕ) : ℂ) * ((m + 2 : ℕ) : ℂ) =
            (((m + 2).choose i : ℕ) : ℂ) * ((m + 1 - i + 1 : ℕ) : ℂ) := by exact_mod_cast hch
        have hden : ((m + 1 - i + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp [hden]
        rw [mul_comm (((m + 2).choose i : ℕ) : ℂ) (iteratedDeriv i B 0), mul_assoc, ← hchC]
        ring
      have hbern := congrArg (Rat.cast (K := ℂ)) (sum_bernoulli (m + 2))
      rw [ite_eq_right (by omega), Rat.cast_sum, Rat.cast_zero] at hbern
      have heq := hscaled.trans hbern.symm
      rw [Finset.sum_range_succ (f := fun i ↦ (((m + 2).choose i : ℕ) : ℂ) * iteratedDeriv i B 0)
          (m + 1),
        Finset.sum_range_succ
          (f := fun i ↦ (((((m + 2).choose i : ℕ) : ℚ) * bernoulli i : ℚ) : ℂ))
          (m + 1)] at heq
      have hlow : ∑ i ∈ Finset.range (m + 1),
          (((m + 2).choose i : ℕ) : ℂ) * iteratedDeriv i B 0 =
          ∑ i ∈ Finset.range (m + 1),
            (((((m + 2).choose i : ℕ) : ℚ) * bernoulli i : ℚ) : ℂ) :=
        Finset.sum_congr rfl fun i hi ↦ by
          rw [Rat.cast_mul, Rat.cast_natCast, ih i (Finset.mem_range.mp hi)]
      rw [hlow] at heq
      have heq' : (((m + 2).choose (m + 1) : ℕ) : ℂ) * iteratedDeriv (m + 1) B 0 =
          (((((m + 2).choose (m + 1) : ℕ) : ℚ) * bernoulli (m + 1) : ℚ) : ℂ) := by
        linear_combination heq
      rw [Rat.cast_mul, Rat.cast_natCast, Nat.choose_succ_self_right] at heq'
      exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr (by omega) : ((m + 2 : ℕ) : ℂ) ≠ 0) heq'

/-- The $n$-th derivative of $(dslope\;\exp\;0)^{-l}$ at $0$ equals `higherOrderBernoulli l n`. -/
theorem iteratedDeriv_dslope_exp_inv_pow_zero (l n : ℕ) :
    iteratedDeriv n (fun x ↦ (dslope Complex.exp 0 x)⁻¹ ^ l) 0 =
      (higherOrderBernoulli l n : ℂ) := by
  let B : ℂ → ℂ := fun x ↦ (dslope Complex.exp 0 x)⁻¹
  have han_B : AnalyticAt ℂ B 0 :=
    (analyticAt_dslope_exp 0).inv (by rw [dslope_exp_zero]; exact one_ne_zero)
  induction l generalizing n with
  | zero =>
    simp only [pow_zero, higherOrderBernoulli_zero_left]
    cases n with
    | zero => simp
    | succ n =>
      rw [iteratedDeriv_const, ite_eq_right (Nat.succ_ne_zero n),
        ite_eq_right (Nat.succ_ne_zero n), Rat.cast_zero]
  | succ l ih =>
    have hpow : (fun x : ℂ ↦ B x ^ (l + 1)) = (fun x ↦ B x ^ l) * B :=
      funext fun x ↦ by rw [pow_succ]; rfl
    have han_Bl : AnalyticAt ℂ (fun x : ℂ ↦ B x ^ l) 0 := han_B.pow l
    change iteratedDeriv n (fun x ↦ B x ^ (l + 1)) 0 = _
    rw [hpow, iteratedDeriv_mul han_Bl.contDiffAt han_B.contDiffAt,
      higherOrderBernoulli_add_order l 1 n, Rat.cast_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [ih i, iteratedDeriv_dslope_exp_inv_zero (n - i), ← higherOrderBernoulli_one_left (n - i)]
    push_cast; rfl

/-- Shift identity (Eq. 16): $(e^{z_k + x} + 1)^{-l} = (-1)^l (e^x - 1)^{-l}$. -/
theorem exp_add_one_inv_pow_shift (k l : ℕ) (x : ℂ) :
    (Complex.exp (polePt k + x) + 1)⁻¹ ^ l = (-1 : ℂ) ^ l * (Complex.exp x - 1)⁻¹ ^ l := by
  rw [Complex.exp_add, exp_polePt_eq_neg_one,
    show -1 * Complex.exp x + 1 = -(Complex.exp x - 1) by ring, inv_neg, neg_eq_neg_one_mul,
    mul_pow]

/-- Shift identity (Eq. 17): $(e^{-(z_k + x)} + 1)^{-l} = e^{lx} (e^x - 1)^{-l}$. -/
theorem exp_neg_add_one_inv_pow_shift (k l : ℕ) (x : ℂ) :
    (Complex.exp (-(polePt k + x)) + 1)⁻¹ ^ l =
      Complex.exp (x * l) * (Complex.exp x - 1)⁻¹ ^ l := by
  rw [neg_add, Complex.exp_add, exp_neg_polePt_eq_neg_one]
  have h1 : -1 * Complex.exp (-x) + 1 = Complex.exp (-x) * (Complex.exp x - 1) := by
    rw [mul_sub, Complex.exp_neg, inv_mul_cancel₀ (Complex.exp_ne_zero x)]; ring
  rw [h1, mul_inv, mul_pow, ← Complex.exp_neg, neg_neg, ← Complex.exp_nat_mul, mul_comm (l : ℂ) x]

/-- Higher-order Bernoulli reflection at $x = l$: $B_n^{(l)}(l) = (-1)^n B_n^{(l)}$. -/
theorem aeval_higherOrderBernoulli_natCast (l n : ℕ) :
    Polynomial.aeval (l : ℂ) (Polynomial.higherOrderBernoulli l n) =
      (-1 : ℂ) ^ n * (higherOrderBernoulli l n : ℂ) := by
  have h := Polynomial.aeval_higherOrderBernoulli_sub (R := ℂ) l n 0
  rwa [sub_zero, Polynomial.aeval_higherOrderBernoulli_zero, eq_ratCast] at h

/-- Taylor derivative of $x \mapsto e^{lx} (dslope\;\exp\;0\;x)^{-l}$ at $0$. -/
theorem iteratedDeriv_exp_mul_dslope_inv_pow_zero (l n : ℕ) :
    iteratedDeriv n (fun x ↦ Complex.exp (x * l) * (dslope Complex.exp 0 x)⁻¹ ^ l) 0 =
      (-1 : ℂ) ^ n * (higherOrderBernoulli l n : ℂ) := by
  let B : ℂ → ℂ := fun x ↦ (dslope Complex.exp 0 x)⁻¹
  have han_B : AnalyticAt ℂ B 0 :=
    (analyticAt_dslope_exp 0).inv (by rw [dslope_exp_zero]; exact one_ne_zero)
  have han_Bl : AnalyticAt ℂ (fun x : ℂ ↦ B x ^ l) 0 := han_B.pow l
  have han_exp : AnalyticAt ℂ (fun x : ℂ ↦ Complex.exp ((l : ℂ) * x)) 0 := by fun_prop
  have hfun : (fun x : ℂ ↦ Complex.exp (x * l) * B x ^ l) =
      (fun x : ℂ ↦ B x ^ l) * (fun x : ℂ ↦ Complex.exp ((l : ℂ) * x)) :=
    funext fun x ↦ by rw [Pi.mul_apply, mul_comm (B x ^ l), mul_comm x (l : ℂ)]
  change iteratedDeriv n (fun x : ℂ ↦ Complex.exp (x * l) * B x ^ l) 0 = _
  rw [hfun, iteratedDeriv_mul han_Bl.contDiffAt han_exp.contDiffAt,
    ← aeval_higherOrderBernoulli_natCast l n, Polynomial.aeval_higherOrderBernoulli]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [iteratedDeriv_dslope_exp_inv_pow_zero l i, iteratedDeriv_exp_const_mul_eq (l : ℂ) (n - i) 0,
    mul_zero, Complex.exp_zero, mul_one, eq_ratCast]

private lemma sum_Icc_one_eq_range {α : Type*} [AddCommMonoid α] (m : ℕ) (f : ℕ → α) :
    ∑ j ∈ Finset.Icc 1 m, f j = ∑ i ∈ Finset.range m, f (i + 1) := by
  refine Finset.sum_bij (fun j _ ↦ j - 1) ?_ ?_ ?_ ?_
  · intro j hj; rw [Finset.mem_Icc] at hj; rw [Finset.mem_range]; omega
  · intro j₁ hj₁ j₂ hj₂ h; rw [Finset.mem_Icc] at hj₁ hj₂; omega
  · intro i hi; rw [Finset.mem_range] at hi
    exact ⟨i + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro j hj; rw [Finset.mem_Icc] at hj; rw [Nat.sub_add_cancel hj.1]

private lemma sum_Icc_one_eq_fin {α : Type*} [AddCommMonoid α] (m : ℕ) (f : ℕ → α) :
    ∑ l ∈ Finset.Icc 1 m, f l = ∑ l : Fin m, f (l.1 + 1) := by
  rw [sum_Icc_one_eq_range, Fin.sum_univ_eq_sum_range (n := m) (fun l ↦ f (l + 1))]

private lemma choose_mul_iteratedDeriv_inv_div_factorial {l₀ i : ℕ} (hi : i ≤ l₀)
    {z₀ : ℂ} (hz₀ : z₀ ≠ 0) :
    (l₀.choose i : ℂ) * iteratedDeriv i (fun z : ℂ ↦ z⁻¹) z₀ / (l₀.factorial : ℂ) =
      (-1 : ℂ) ^ i / (((l₀ - i).factorial : ℂ) * z₀ ^ (i + 1)) := by
  rw [iteratedDeriv_inv_of_ne_zero i hz₀]
  have hch : (l₀.choose i : ℂ) * (i.factorial : ℂ) * ((l₀ - i).factorial : ℂ) =
      (l₀.factorial : ℂ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hi
  have hl0 : (l₀.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero l₀)
  have hli : ((l₀ - i).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (l₀ - i))
  field_simp [hz₀, hl0, hli]
  exact hch

/-- Residue of $1 / (z (e^z + 1)^l)$ at $z_k = (2k + 1)\pi i$ equals $D_l(z_k)$ (Eqs. 18–21). -/
theorem residue_inv_mul_exp_add_one_pow {l : ℕ} (hl : 1 ≤ l) (k : ℕ) :
    TauCeti.Contour.residue (fun z ↦ 1 / (z * (Complex.exp z + 1) ^ l)) (polePt k) =
      dEval l (polePt k) := by
  obtain ⟨l₀, rfl⟩ := Nat.exists_eq_add_of_le' hl
  let z₀ := polePt k
  let E : ℂ → ℂ := dslope Complex.exp 0
  let B : ℂ → ℂ := fun x ↦ (E x)⁻¹
  let g : ℂ → ℂ := fun z ↦ (-1 : ℂ) ^ (l₀ + 1) * (z⁻¹ * B (z - z₀) ^ (l₀ + 1))
  have hz₀ : z₀ ≠ 0 := polePt_ne_zero k
  have han_B : AnalyticAt ℂ B 0 :=
    (analyticAt_dslope_exp 0).inv
      (show E 0 ≠ 0 by rw [show E 0 = 1 from dslope_exp_zero]; norm_num)
  have han_Bz : AnalyticAt ℂ (fun z ↦ B (z - z₀) ^ (l₀ + 1)) z₀ :=
    (han_B.comp_of_eq (analyticAt_id.sub analyticAt_const) (sub_self z₀)).pow (l₀ + 1)
  have han_inv : AnalyticAt ℂ (fun z : ℂ ↦ z⁻¹) z₀ := analyticAt_id.inv hz₀
  have han_g : AnalyticAt ℂ g z₀ := analyticAt_const.mul (han_inv.mul han_Bz)
  have hfg : (fun z ↦ 1 / (z * (Complex.exp z + 1) ^ (l₀ + 1))) =ᶠ[𝓝[≠] z₀]
      fun z ↦ g z / (z - z₀) ^ (l₀ + 1) := by
    refine Filter.Eventually.of_forall fun z ↦ ?_
    have hexp : Complex.exp z + 1 = (-1 : ℂ) * ((z - z₀) * E (z - z₀)) := by
      conv_lhs => rw [show z = z₀ + (z - z₀) by ring, Complex.exp_add, exp_polePt_eq_neg_one]
      dsimp only [E]; rw [mul_dslope_exp_eq (z - z₀)]; ring
    have hneg_inv : ((-1 : ℂ) ^ (l₀ + 1))⁻¹ = (-1 : ℂ) ^ (l₀ + 1) := by
      rw [← inv_pow, inv_neg, inv_one]
    dsimp only [g, B]
    rw [hexp, mul_pow, mul_pow, one_div, mul_inv, mul_inv, mul_inv, hneg_inv, div_eq_mul_inv,
      inv_pow]; ring
  rw [TauCeti.Contour.residue_congr_nhdsNE hfg,
    TauCeti.Contour.residue_div_sub_pow_of_analyticAt han_g l₀,
    show g = fun z ↦ (-1 : ℂ) ^ (l₀ + 1) * ((fun z : ℂ ↦ z⁻¹) *
      (fun z ↦ B (z - z₀) ^ (l₀ + 1))) z from rfl,
    iteratedDeriv_const_mul _ (han_inv.mul han_Bz).contDiffAt,
    iteratedDeriv_mul han_inv.contDiffAt han_Bz.contDiffAt, dEval_def, sum_Icc_one_eq_range,
    ← Finset.sum_neg_distrib, Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hil : i ≤ l₀ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hshift : iteratedDeriv (l₀ - i) (fun z ↦ B (z - z₀) ^ (l₀ + 1)) z₀ =
      (higherOrderBernoulli (l₀ + 1) (l₀ - i) : ℂ) := by
    have hcomp :=
      congrFun (iteratedDeriv_comp_sub_const (l₀ - i) (fun x ↦ B x ^ (l₀ + 1)) z₀) z₀
    rw [sub_self] at hcomp
    exact hcomp.trans (iteratedDeriv_dslope_exp_inv_pow_zero (l₀ + 1) (l₀ - i))
  have hli : ((l₀ - i).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (l₀ - i))
  have hsign : (-1 : ℂ) ^ (l₀ + 1) * (-1 : ℂ) ^ i = -((-1 : ℂ) ^ (l₀ - i)) := by
    rw [← pow_add, show l₀ + 1 + i = (l₀ - i) + (2 * i + 1) by omega, pow_add, pow_add, pow_mul]
    norm_num
  rw [hshift, show (-1 : ℂ) ^ (l₀ + 1) * ((l₀.choose i : ℂ) *
      iteratedDeriv i (fun z : ℂ ↦ z⁻¹) z₀ * (higherOrderBernoulli (l₀ + 1) (l₀ - i) : ℂ)) /
      (l₀.factorial : ℂ) = (-1 : ℂ) ^ (l₀ + 1) * (higherOrderBernoulli (l₀ + 1) (l₀ - i) : ℂ) *
      ((l₀.choose i : ℂ) * iteratedDeriv i (fun z : ℂ ↦ z⁻¹) z₀ / (l₀.factorial : ℂ)) by ring,
    choose_mul_iteratedDeriv_inv_div_factorial hil hz₀,
    bCoeff_apply_of_le (by omega) (by omega), show l₀ + 1 - (i + 1) = l₀ - i by omega]
  dsimp only [z₀]; push_cast; field_simp [polePt_ne_zero k, hli]
  rw [mul_right_comm ((-1 : ℂ) ^ (l₀ + 1)), hsign]; ring

/-- Residue of $1 / (z (e^{-z} + 1)^l)$ at $z_k = (2k + 1)\pi i$. -/
theorem residue_inv_mul_exp_neg_add_one_pow {l : ℕ} (hl : 1 ≤ l) (k : ℕ) :
    TauCeti.Contour.residue (fun z ↦ 1 / (z * (Complex.exp (-z) + 1) ^ l)) (polePt k) =
      ∑ j ∈ Finset.Icc 1 l, (-1 : ℂ) ^ (j - 1) * (bCoeff l j : ℂ) / (polePt k) ^ j := by
  obtain ⟨l₀, rfl⟩ := Nat.exists_eq_add_of_le' hl
  let z₀ := polePt k
  let E : ℂ → ℂ := dslope Complex.exp 0
  let B : ℂ → ℂ := fun x ↦ (E x)⁻¹
  let h : ℂ → ℂ := fun z ↦ z⁻¹ * (Complex.exp ((z - z₀) * (l₀ + 1)) * B (z - z₀) ^ (l₀ + 1))
  have hz₀ : z₀ ≠ 0 := polePt_ne_zero k
  have han_B : AnalyticAt ℂ B 0 :=
    (analyticAt_dslope_exp 0).inv
      (show E 0 ≠ 0 by rw [show E 0 = 1 from dslope_exp_zero]; norm_num)
  have han_expB : AnalyticAt ℂ
      (fun z ↦ Complex.exp ((z - z₀) * (l₀ + 1)) * B (z - z₀) ^ (l₀ + 1)) z₀ :=
    (by fun_prop : AnalyticAt ℂ (fun z ↦ Complex.exp ((z - z₀) * (l₀ + 1))) z₀).mul
      ((han_B.comp_of_eq (analyticAt_id.sub analyticAt_const) (sub_self z₀)).pow (l₀ + 1))
  have han_inv : AnalyticAt ℂ (fun z : ℂ ↦ z⁻¹) z₀ := analyticAt_id.inv hz₀
  have han_h : AnalyticAt ℂ h z₀ := han_inv.mul han_expB
  have hfg : (fun z ↦ 1 / (z * (Complex.exp (-z) + 1) ^ (l₀ + 1))) =ᶠ[𝓝[≠] z₀]
      fun z ↦ h z / (z - z₀) ^ (l₀ + 1) := by
    refine Filter.Eventually.of_forall fun z ↦ ?_
    have hexp : Complex.exp (-z) + 1 =
        Complex.exp (-(z - z₀)) * ((z - z₀) * E (z - z₀)) := by
      conv_lhs => rw [show -z = -z₀ + -(z - z₀) by ring, Complex.exp_add,
        exp_neg_polePt_eq_neg_one]
      have hmul_neg : Complex.exp (-(z - z₀)) * (Complex.exp (z - z₀) - 1) =
          1 - Complex.exp (-(z - z₀)) := by
        rw [mul_sub, Complex.exp_neg, inv_mul_cancel₀ (Complex.exp_ne_zero _)]; ring
      dsimp only [E]
      rw [show -1 * Complex.exp (-(z - z₀)) + 1 = 1 - Complex.exp (-(z - z₀)) by ring, ← hmul_neg,
        ← mul_dslope_exp_eq (z - z₀)]
    have hexp_inv : ((Complex.exp (-(z - z₀))) ^ (l₀ + 1))⁻¹ =
        Complex.exp ((z - z₀) * (l₀ + 1)) := by
      rw [← inv_pow, ← Complex.exp_neg, neg_neg, ← Complex.exp_nat_mul]
      congr 1; push_cast; ring
    dsimp only [h, B]
    rw [hexp, mul_pow, mul_pow, one_div, mul_inv, mul_inv, mul_inv, hexp_inv, div_eq_mul_inv,
      inv_pow]; ring
  rw [TauCeti.Contour.residue_congr_nhdsNE hfg,
    TauCeti.Contour.residue_div_sub_pow_of_analyticAt han_h l₀,
    show h = (fun z : ℂ ↦ z⁻¹) *
        (fun z ↦ Complex.exp ((z - z₀) * (l₀ + 1)) * B (z - z₀) ^ (l₀ + 1)) from rfl,
    iteratedDeriv_mul han_inv.contDiffAt han_expB.contDiffAt, sum_Icc_one_eq_range,
    Finset.sum_div]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hil : i ≤ l₀ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hshift : iteratedDeriv (l₀ - i)
      (fun z ↦ Complex.exp ((z - z₀) * (l₀ + 1)) * B (z - z₀) ^ (l₀ + 1)) z₀ =
      (-1 : ℂ) ^ (l₀ - i) * (higherOrderBernoulli (l₀ + 1) (l₀ - i) : ℂ) := by
    have hcomp := congrFun (iteratedDeriv_comp_sub_const (l₀ - i)
      (fun x ↦ Complex.exp (x * (l₀ + 1)) * B x ^ (l₀ + 1)) z₀) z₀
    rw [sub_self] at hcomp
    have h0 := iteratedDeriv_exp_mul_dslope_inv_pow_zero (l₀ + 1) (l₀ - i)
    push_cast at h0; exact hcomp.trans h0
  have hli : ((l₀ - i).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (l₀ - i))
  rw [hshift, mul_div_right_comm, choose_mul_iteratedDeriv_inv_div_factorial hil hz₀,
    bCoeff_apply_of_le (by omega) (by omega), show l₀ + 1 - (i + 1) = l₀ - i by omega,
    show i + 1 - 1 = i by omega]
  dsimp only [z₀]; push_cast; field_simp [polePt_ne_zero k, hli]

end BernoulliDslopeAndResidues

/-! ### 3. Lemma 3.1 (Existence + Uniqueness) and Corollary 3.1 -/

section LemmaThreeOneAndCorollary

private lemma intervalIntegrable_indentedRectBoundary {n : ℕ} {ε : ℝ} {f : ℂ → ℂ}
    (hf : ContinuousOn f (indentedRectBoundary (2 * (n : ℝ) * Real.pi) ε '' Set.Icc 0 4)) :
    IntervalIntegrable
      (fun t ↦ deriv (indentedRectBoundary (2 * (n : ℝ) * Real.pi) ε) t •
        f (indentedRectBoundary (2 * (n : ℝ) * Real.pi) ε t))
      volume 0 4 := by
  have hγ_pc1 := isPiecewiseC1On_indentedRectBoundary (2 * (n : ℝ) * Real.pi) ε
  exact hγ_pc1.intervalIntegrable_deriv.smul_continuousOn
    (hf.comp hγ_pc1.continuousOn
      (by rw [Set.uIcc_of_le (by norm_num)]; exact Set.mapsTo_image _ _))

private lemma intervalIntegral_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℂ} {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    (∫ t in a..b, ∑ i ∈ s, f i t) = ∑ i ∈ s, ∫ t in a..b, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    simp_rw [Finset.sum_insert hx]
    have hfs : IntervalIntegrable (fun t ↦ ∑ i ∈ s, f i t) volume a b := by
      rw [show (fun t ↦ ∑ i ∈ s, f i t) = ∑ i ∈ s, f i from funext fun _ ↦ by simp]
      exact IntervalIntegrable.sum s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [intervalIntegral.integral_add (hf x (Finset.mem_insert_self x s)) hfs,
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma integral_indentedRectBoundary_const_div_exp_add_one_pow {n : ℕ} (hn : 1 ≤ n)
    {ε : ℝ} (hε : 0 < ε) (hεpi : ε < Real.pi) (c : ℂ) (l : ℕ) :
    ∫ t in (0 : ℝ)..4,
      deriv (indentedRectBoundary (2 * (n : ℝ) * Real.pi) ε) t •
        (c / (indentedRectBoundary (2 * (n : ℝ) * Real.pi) ε t *
          (Complex.exp (indentedRectBoundary (2 * (n : ℝ) * Real.pi) ε t) + 1) ^ l)) =
      2 * (Real.pi : ℂ) * Complex.I * ∑ k ∈ Finset.range n,
        c * TauCeti.Contour.residue (fun z ↦ 1 / (z * (Complex.exp z + 1) ^ l)) (polePt k) := by
  have hf : DifferentiableOn ℂ (fun z ↦ c / (z * (Complex.exp z + 1) ^ l))
      (indentedDomain (2 * (n : ℝ) * Real.pi) ε \ (poleFinset n : Set ℂ)) :=
    ((differentiableOn_inv_mul_exp_add_one_pow (n := n) (ε := ε) hε l).const_mul c).congr
      fun z _ ↦ by rw [mul_one_div]
  have hres := classicalResidueTheorem_indentedRectBoundary hε (eps_lt_two_mul_pi hn hεpi)
    (poleFinset_subset_openRect hε hεpi) hf (fun _ _ ↦ by fun_prop)
  rw [hres, poleFinset_def, Finset.sum_image (fun k₁ _ k₂ _ h ↦ polePt_injective h)]
  congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [show (fun z ↦ c / (z * (Complex.exp z + 1) ^ l)) =
      fun z ↦ c * (1 / (z * (Complex.exp z + 1) ^ l)) from funext fun _ ↦ (mul_one_div _ _).symm,
    TauCeti.Contour.residue_const_mul]

private lemma integral_indentedRectBoundary_const_div_exp_neg_add_one_pow {n : ℕ} (hn : 1 ≤ n)
    {ε : ℝ} (hε : 0 < ε) (hεpi : ε < Real.pi) (c : ℂ) (l : ℕ) :
    ∫ t in (0 : ℝ)..4,
      deriv (indentedRectBoundary (2 * (n : ℝ) * Real.pi) ε) t •
        (c / (indentedRectBoundary (2 * (n : ℝ) * Real.pi) ε t *
          (Complex.exp (-indentedRectBoundary (2 * (n : ℝ) * Real.pi) ε t) + 1) ^ l)) =
      2 * (Real.pi : ℂ) * Complex.I * ∑ k ∈ Finset.range n,
        c * TauCeti.Contour.residue
          (fun z ↦ 1 / (z * (Complex.exp (-z) + 1) ^ l)) (polePt k) := by
  have hf : DifferentiableOn ℂ (fun z ↦ c / (z * (Complex.exp (-z) + 1) ^ l))
      (indentedDomain (2 * (n : ℝ) * Real.pi) ε \ (poleFinset n : Set ℂ)) :=
    ((differentiableOn_inv_mul_exp_neg_add_one_pow (n := n) (ε := ε) hε l).const_mul c).congr
      fun z _ ↦ by rw [mul_one_div]
  have hres := classicalResidueTheorem_indentedRectBoundary hε (eps_lt_two_mul_pi hn hεpi)
    (poleFinset_subset_openRect hε hεpi) hf (fun _ _ ↦ by fun_prop)
  rw [hres, poleFinset_def, Finset.sum_image (fun k₁ _ k₂ _ h ↦ polePt_injective h)]
  congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [show (fun z ↦ c / (z * (Complex.exp (-z) + 1) ^ l)) =
      fun z ↦ c * (1 / (z * (Complex.exp (-z) + 1) ^ l)) from
        funext fun _ ↦ (mul_one_div _ _).symm,
    TauCeti.Contour.residue_const_mul]

private lemma sum_fin_mul_dEval (m : ℕ) (w : Fin m → ℚ) (z : ℂ) :
    ∑ l : Fin m, (w l : ℂ) * dEval (l.1 + 1) z =
      - ∑ i : Fin m, (((coeffMatrix m).mulVec w i : ℚ) : ℂ) / z ^ (i.1 + 1) := by
  have hterm : ∀ l : Fin m, (w l : ℂ) * dEval (l.1 + 1) z =
      - ∑ i : Fin m, ((bCoeff (l.1 + 1) (i.1 + 1) * w l : ℚ) : ℂ) / z ^ (i.1 + 1) := by
    intro l
    rw [dEval_def, mul_neg, neg_inj, Finset.mul_sum]
    have hfin : ∑ i : Fin m, ((bCoeff (l.1 + 1) (i.1 + 1) * w l : ℚ) : ℂ) / z ^ (i.1 + 1) =
        ∑ j ∈ Finset.Icc 1 m, (w l : ℂ) * ((bCoeff (l.1 + 1) j : ℂ) / z ^ j) := by
      rw [sum_Icc_one_eq_fin m (fun j ↦ (w l : ℂ) * ((bCoeff (l.1 + 1) j : ℂ) / z ^ j))]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; push_cast; ring
    rw [hfin, show Finset.Icc 1 m = Finset.Icc 1 (l.1 + 1) ∪ Finset.Icc (l.1 + 2) m by
        ext j; simp only [Finset.mem_Icc, Finset.mem_union]; omega,
      Finset.sum_union (Finset.disjoint_left.mpr fun j hj1 hj2 ↦ by
        rw [Finset.mem_Icc] at hj1 hj2; omega)]
    have htail : ∑ j ∈ Finset.Icc (l.1 + 2) m,
        (w l : ℂ) * ((bCoeff (l.1 + 1) j : ℂ) / z ^ j) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        rw [bCoeff_eq_zero_of_lt (by rw [Finset.mem_Icc] at hj; omega)]; simp
    rw [htail, add_zero]
  simp_rw [hterm, Finset.sum_neg_distrib]
  rw [neg_inj, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.mulVec, dotProduct, Rat.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun l _ ↦ by rw [coeffMatrix_apply]

/-- Residue collapse $\sum_{l=1}^m w_l D_l(z) = S / z^m$ for the `wCoeff m S` solution. -/
theorem sum_wCoeff_mul_dEval {m : ℕ} (hm : 1 ≤ m) (S : ℚ) (z : ℂ) :
    ∑ l ∈ Finset.Icc 1 m, (wCoeff m S l : ℂ) * dEval l z = (S : ℂ) / z ^ m := by
  rw [sum_Icc_one_eq_fin m (fun l ↦ (wCoeff m S l : ℂ) * dEval l z), sum_fin_mul_dEval,
    coeffMatrix_mulVec_wCoeff]
  let imax : Fin m := ⟨m - 1, by omega⟩
  rw [Finset.sum_eq_single imax]
  · simp only [imax, show m - 1 + 1 = m by omega, ↓reduceIte, Rat.cast_neg]; ring
  · intro i _ hi
    have hne : i.1 + 1 ≠ m := fun heq ↦ hi (Fin.ext (by change i.1 = m - 1; omega))
    dsimp only; rw [ite_eq_right hne, Rat.cast_zero, zero_div]
  · intro hmem; exfalso; exact hmem (Finset.mem_univ imax)

private lemma two_pi_I_mul_sum_div_polePt_pow {m : ℕ} (hm : 1 ≤ m) (n : ℕ) (S : ℂ) :
    2 * (Real.pi : ℂ) * Complex.I * ∑ k ∈ Finset.range n, S / (polePt k) ^ m =
      2 * S / (Complex.I * (Real.pi : ℂ)) ^ (m - 1) *
        (Harmonic.oddHarmonic n (m : ℝ) : ℂ) := by
  rw [Harmonic.oddHarmonic_natCast_eq_sum_range, Complex.ofReal_sum, Finset.mul_sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hp : polePt k = (2 * (k : ℂ) + 1) * ((Real.pi : ℂ) * Complex.I) := by
    rw [polePt_def]; push_cast; ring
  have hsplit : ((Real.pi : ℂ) * Complex.I) ^ m =
      ((Real.pi : ℂ) * Complex.I) * ((Complex.I * (Real.pi : ℂ)) ^ (m - 1)) := by
    conv_lhs => rw [← Nat.sub_add_cancel hm, pow_succ']
    ring
  have h2k : (2 * (k : ℂ) + 1) ^ m ≠ 0 :=
    pow_ne_zero _ (by exact_mod_cast (by positivity : (0 : ℝ) < 2 * (k : ℝ) + 1).ne')
  have hpiI : (Real.pi : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) Complex.I_ne_zero
  have hIpi_pow : (Complex.I * (Real.pi : ℂ)) ^ (m - 1) ≠ 0 :=
    pow_ne_zero _ (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
  rw [hp, mul_pow, hsplit]; push_cast; field_simp [h2k, hpiI, hIpi_pow]

private lemma contour_sum_fin_eq_residue_sum {m n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε)
    (hεpi : ε < Real.pi) (w : Fin m → ℚ) :
    ∑ l : Fin m, ∫ t in (0 : ℝ)..4,
      deriv (indentedRectBoundary (2 * (n : ℝ) * Real.pi) ε) t •
        ((w l : ℂ) / (indentedRectBoundary (2 * (n : ℝ) * Real.pi) ε t *
          (Complex.exp (indentedRectBoundary (2 * (n : ℝ) * Real.pi) ε t) + 1) ^ (l.1 + 1))) =
      2 * (Real.pi : ℂ) * Complex.I * ∑ k ∈ Finset.range n,
        (- ∑ i : Fin m, (((coeffMatrix m).mulVec w i : ℚ) : ℂ) / (polePt k) ^ (i.1 + 1)) := by
  have hterm : ∀ l : Fin m, ∫ t in (0 : ℝ)..4,
      deriv (indentedRectBoundary (2 * (n : ℝ) * Real.pi) ε) t •
        ((w l : ℂ) / (indentedRectBoundary (2 * (n : ℝ) * Real.pi) ε t *
          (Complex.exp (indentedRectBoundary (2 * (n : ℝ) * Real.pi) ε t) + 1) ^ (l.1 + 1))) =
      2 * (Real.pi : ℂ) * Complex.I * ∑ k ∈ Finset.range n,
        (w l : ℂ) * dEval (l.1 + 1) (polePt k) := by
    intro l
    rw [integral_indentedRectBoundary_const_div_exp_add_one_pow hn hε hεpi (w l : ℂ) (l.1 + 1)]
    congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [residue_inv_mul_exp_add_one_pow (Nat.succ_pos l.1) k]
  simp_rw [hterm]
  rw [← Finset.mul_sum, Finset.sum_comm]
  congr 1; exact Finset.sum_congr rfl fun k _ ↦ sum_fin_mul_dEval m w (polePt k)

/-- Contour sum with weights `wCoeff m S` expressed via `Harmonic.oddHarmonic`. -/
theorem contour_sum_wCoeff_eq_oddHarmonic {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) {ε : ℝ}
    (hε : 0 < ε) (hεpi : ε < Real.pi) (S : ℚ) :
    ∑ l ∈ Finset.Icc 1 m, ∫ t in (0 : ℝ)..4,
      deriv (indentedRectBoundary (2 * (n : ℝ) * Real.pi) ε) t •
        ((wCoeff m S l : ℂ) / (indentedRectBoundary (2 * (n : ℝ) * Real.pi) ε t *
          (Complex.exp (indentedRectBoundary (2 * (n : ℝ) * Real.pi) ε t) + 1) ^ l)) =
      2 * (S : ℂ) / (Complex.I * (Real.pi : ℂ)) ^ (m - 1) *
        (Harmonic.oddHarmonic n (m : ℝ) : ℂ) := by
  have hterm : ∀ l ∈ Finset.Icc 1 m, ∫ t in (0 : ℝ)..4,
      deriv (indentedRectBoundary (2 * (n : ℝ) * Real.pi) ε) t •
        ((wCoeff m S l : ℂ) / (indentedRectBoundary (2 * (n : ℝ) * Real.pi) ε t *
          (Complex.exp (indentedRectBoundary (2 * (n : ℝ) * Real.pi) ε t) + 1) ^ l)) =
      2 * (Real.pi : ℂ) * Complex.I * ∑ k ∈ Finset.range n,
        (wCoeff m S l : ℂ) * dEval l (polePt k) := by
    intro l hl
    rw [integral_indentedRectBoundary_const_div_exp_add_one_pow hn hε hεpi (wCoeff m S l : ℂ) l]
    congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [residue_inv_mul_exp_add_one_pow (Finset.mem_Icc.mp hl).1 k]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_comm,
    Finset.sum_congr rfl fun k _ ↦ sum_wCoeff_mul_dEval hm S (polePt k),
    two_pi_I_mul_sum_div_polePt_pow hm n (S : ℂ)]

/-- Contour sum identity for `wCoeff m S` in terms of $\zeta(m)$ and the tail series
(Lemma 3.1). -/
theorem lemma_3_1_wCoeff_eq {m n : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n) {ε : ℝ}
    (hε : 0 < ε) (hεpi : ε < Real.pi) (S : ℚ) :
    ∑ l ∈ Finset.Icc 1 m, ∫ t in (0 : ℝ)..4,
      deriv (indentedRectBoundary (2 * (n : ℝ) * Real.pi) ε) t •
        ((wCoeff m S l : ℂ) / (indentedRectBoundary (2 * (n : ℝ) * Real.pi) ε t *
          (Complex.exp (indentedRectBoundary (2 * (n : ℝ) * Real.pi) ε t) + 1) ^ l)) =
      2 * (S : ℂ) / (Complex.I * (Real.pi : ℂ)) ^ (m - 1) *
        (((1 - 1 / (2 : ℝ) ^ m) * (riemannZeta (m : ℂ)).re -
          ∑' k : ℕ, 1 / (2 * (k : ℝ) + 2 * (n : ℝ) + 1) ^ m : ℝ) : ℂ) := by
  rw [contour_sum_wCoeff_eq_oddHarmonic (by omega) hn hε hεpi S]
  congr 2; rw [Harmonic.tsum_one_div_two_mul_add_pow hm n]; ring

/-- Uniqueness half of Lemma 3.1: any rational weight vector satisfying the contour identity
across all $n \ge 1$ and $\varepsilon \in (0, \pi)$ equals `wCoeff m S`. -/
theorem eq_wCoeff_of_contour_sum_eq {m : ℕ} (hm : 2 ≤ m) (S : ℚ) (w : Fin m → ℚ)
    (hw : ∀ n : ℕ, 1 ≤ n → ∀ ε ∈ Set.Ioo (0 : ℝ) Real.pi,
      ∑ l : Fin m, ∫ t in (0 : ℝ)..4,
        deriv (indentedRectBoundary (2 * (n : ℝ) * Real.pi) ε) t •
          ((w l : ℂ) / (indentedRectBoundary (2 * (n : ℝ) * Real.pi) ε t *
            (Complex.exp (indentedRectBoundary (2 * (n : ℝ) * Real.pi) ε t) + 1) ^ (l.1 + 1))) =
        2 * (S : ℂ) / (Complex.I * (Real.pi : ℂ)) ^ (m - 1) *
          (((1 - 1 / (2 : ℝ) ^ m) * (riemannZeta (m : ℂ)).re -
            ∑' k : ℕ, 1 / (2 * (k : ℝ) + 2 * (n : ℝ) + 1) ^ m : ℝ) : ℂ)) :
    ∀ l : Fin m, w l = wCoeff m S (l.1 + 1) := by
  let v : Fin m → ℚ := (coeffMatrix m).mulVec w
  have hsum_n : ∀ n : ℕ, 1 ≤ n →
      ∑ k ∈ Finset.range n, (- ∑ i : Fin m, (v i : ℂ) / (polePt k) ^ (i.1 + 1)) =
        ∑ k ∈ Finset.range n, (S : ℂ) / (polePt k) ^ m := by
    intro n hn
    have hε : Real.pi / 2 ∈ Set.Ioo (0 : ℝ) Real.pi :=
      ⟨by positivity [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have h1 := hw n hn (Real.pi / 2) hε
    rw [contour_sum_fin_eq_residue_sum hn hε.1 hε.2 w, Harmonic.tsum_one_div_two_mul_add_pow hm n,
      sub_sub_cancel, ← two_pi_I_mul_sum_div_polePt_pow (by omega : 1 ≤ m) n (S : ℂ)] at h1
    exact mul_left_cancel₀ (by simp [Real.pi_ne_zero, Complex.I_ne_zero] :
      2 * (Real.pi : ℂ) * Complex.I ≠ 0) h1
  have hpt : ∀ k : ℕ,
      - ∑ i : Fin m, (v i : ℂ) / (polePt k) ^ (i.1 + 1) = (S : ℂ) / (polePt k) ^ m := by
    intro k
    cases k with
    | zero => have h := hsum_n 1 le_rfl; rwa [Finset.sum_range_one, Finset.sum_range_one] at h
    | succ k =>
      have h1 := hsum_n (k + 1) (by omega)
      have h2 := hsum_n (k + 2) (by omega)
      rw [Finset.sum_range_succ (f := fun x ↦ -∑ i : Fin m, (v i : ℂ) / (polePt x) ^ (i.1 + 1))
          (k + 1),
        Finset.sum_range_succ (f := fun x ↦ (S : ℂ) / (polePt x) ^ m) (k + 1), h1] at h2
      exact add_left_cancel h2
  let P : Polynomial ℂ :=
    (∑ i : Fin m, Polynomial.C (-(v i : ℂ) / ((Real.pi : ℂ) * Complex.I) ^ (i.1 + 1)) *
      Polynomial.X ^ (i.1 + 1)) -
      Polynomial.C ((S : ℂ) / ((Real.pi : ℂ) * Complex.I) ^ m) * Polynomial.X ^ m
  have hroot : ∀ k : ℕ, P.IsRoot ((2 * (k : ℂ) + 1)⁻¹) := by
    intro k
    rw [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_finsetSum]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    have hterm : ∀ j : ℕ,
        ((polePt k) ^ j)⁻¹ = ((2 * (k : ℂ) + 1)⁻¹) ^ j / ((Real.pi : ℂ) * Complex.I) ^ j := by
      intro j
      have hp : polePt k = (2 * (k : ℂ) + 1) * ((Real.pi : ℂ) * Complex.I) := by
        rw [polePt_def]; push_cast; ring
      rw [hp, mul_pow, mul_inv, inv_pow, div_eq_mul_inv]
    have hsum_eq : ∑ i : Fin m,
        (-(v i : ℂ) / ((Real.pi : ℂ) * Complex.I) ^ (i.1 + 1)) * (2 * (k : ℂ) + 1)⁻¹ ^ (i.1 + 1) =
        - ∑ i : Fin m, (v i : ℂ) / (polePt k) ^ (i.1 + 1) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [div_eq_mul_inv, div_eq_mul_inv, hterm (i.1 + 1)]; ring
    rw [hsum_eq, hpt k, div_eq_mul_inv, div_eq_mul_inv, hterm m]; ring
  have hP0 : P = 0 := by
    by_contra hne
    let S_roots : Finset ℂ :=
      (Finset.range (P.natDegree + 1)).image (fun k : ℕ ↦ (2 * (k : ℂ) + 1)⁻¹)
    have hinj : Function.Injective (fun k : ℕ ↦ (2 * (k : ℂ) + 1)⁻¹) := by
      intro k₁ k₂ heq
      have hdiff : ((2 * k₁ + 1 : ℕ) : ℂ) = ((2 * k₂ + 1 : ℕ) : ℂ) := by
        push_cast; simpa using congrArg Inv.inv heq
      have hnat := Nat.cast_injective (R := ℂ) hdiff; omega
    have hcard : S_roots.card = P.natDegree + 1 := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
    have hsub : S_roots ⊆ P.roots.toFinset := by
      rintro x hx; obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx
      exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hne).mpr (hroot k))
    have hle := (Finset.card_le_card hsub).trans (Multiset.toFinset_card_le P.roots)
    have hdeg := Polynomial.card_roots' P
    omega
  have hv : v = fun i ↦ if i.1 + 1 = m then -S else 0 := by
    ext i
    have hcoeff := congrArg (fun Q : Polynomial ℂ ↦ Q.coeff (i.1 + 1)) hP0
    rw [Polynomial.coeff_zero, Polynomial.coeff_sub, Polynomial.finsetSum_coeff] at hcoeff
    simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] at hcoeff
    have hsum_coeff : ∑ x : Fin m,
        -(v x : ℂ) / ((Real.pi : ℂ) * Complex.I) ^ (x.1 + 1) *
          (if i.1 + 1 = x.1 + 1 then 1 else 0) =
        -(v i : ℂ) / ((Real.pi : ℂ) * Complex.I) ^ (i.1 + 1) := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro x _ hx; rw [ite_eq_right (fun heq ↦ hx (Fin.ext (by omega))), mul_zero]
      · intro hmem; exfalso; exact hmem (Finset.mem_univ i)
    rw [hsum_coeff] at hcoeff
    have hpiI : ((Real.pi : ℂ) * Complex.I) ^ (i.1 + 1) ≠ 0 :=
      pow_ne_zero _ (mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) Complex.I_ne_zero)
    by_cases him : i.1 + 1 = m
    · rw [ite_eq_left him] at hcoeff; rw [ite_eq_left him]; rw [him] at hcoeff
      have hmul := congrArg (· * ((Real.pi : ℂ) * Complex.I) ^ m)
        (by linear_combination hcoeff :
          -((v i : ℂ) + (S : ℂ)) / ((Real.pi : ℂ) * Complex.I) ^ m = 0)
      rw [zero_mul, div_mul_cancel₀ _ (him ▸ hpiI)] at hmul
      exact Rat.cast_injective (by rw [Rat.cast_neg]; linear_combination -hmul :
        (v i : ℂ) = ((-S : ℚ) : ℂ))
    · rw [ite_eq_right him, mul_zero, sub_zero] at hcoeff; rw [ite_eq_right him]
      have hmul := congrArg (· * ((Real.pi : ℂ) * Complex.I) ^ (i.1 + 1)) hcoeff
      rw [zero_mul, div_mul_cancel₀ _ hpiI] at hmul
      exact Rat.cast_injective (by rw [Rat.cast_zero]; linear_combination -hmul :
        (v i : ℂ) = ((0 : ℚ) : ℂ))
  exact eq_wCoeff_of_coeffMatrix_mulVec_eq m S hv

/-- Lemma 3.1: existence and uniqueness of the rational weights $w_l$ satisfying the contour
integral identity for all $n \ge 1$ and $\varepsilon \in (0, \pi)$. -/
theorem lemma_3_1_existsUnique {m : ℕ} (hm : 2 ≤ m) (S : ℚ) :
    ∃! w : Fin m → ℚ,
      (∀ n : ℕ, 1 ≤ n → ∀ ε ∈ Set.Ioo (0 : ℝ) Real.pi,
        ∑ l : Fin m, ∫ t in (0 : ℝ)..4,
          deriv (indentedRectBoundary (2 * (n : ℝ) * Real.pi) ε) t •
            ((w l : ℂ) / (indentedRectBoundary (2 * (n : ℝ) * Real.pi) ε t *
              (Complex.exp (indentedRectBoundary (2 * (n : ℝ) * Real.pi) ε t) + 1) ^ (l.1 + 1))) =
          2 * (S : ℂ) / (Complex.I * (Real.pi : ℂ)) ^ (m - 1) *
            (((1 - 1 / (2 : ℝ) ^ m) * (riemannZeta (m : ℂ)).re -
              ∑' k : ℕ, 1 / (2 * (k : ℝ) + 2 * (n : ℝ) + 1) ^ m : ℝ) : ℂ)) := by
  refine ⟨fun l : Fin m ↦ wCoeff m S (l.1 + 1), fun n hn ε hε ↦ ?_,
    fun w hw ↦ funext fun l ↦ eq_wCoeff_of_contour_sum_eq hm S w hw l⟩
  rw [← sum_Icc_one_eq_fin m (fun l ↦ ∫ t in (0 : ℝ)..4,
    deriv (indentedRectBoundary (2 * (n : ℝ) * Real.pi) ε) t •
      ((wCoeff m S l : ℂ) / (indentedRectBoundary (2 * (n : ℝ) * Real.pi) ε t *
        (Complex.exp (indentedRectBoundary (2 * (n : ℝ) * Real.pi) ε t) + 1) ^ l)))]
  exact lemma_3_1_wCoeff_eq hm hn hε.1 hε.2 S

/-- Weight sum vanishing $\sum_{l=1}^m w_l = 0$ for any weight vector satisfying Lemma 3.1. -/
theorem lemma_3_1_sum_eq_zero_of_contour_sum_eq {m : ℕ} (hm : 2 ≤ m) (S : ℚ) (w : Fin m → ℚ)
    (hw : ∀ n : ℕ, 1 ≤ n → ∀ ε ∈ Set.Ioo (0 : ℝ) Real.pi,
      ∑ l : Fin m, ∫ t in (0 : ℝ)..4,
        deriv (indentedRectBoundary (2 * (n : ℝ) * Real.pi) ε) t •
          ((w l : ℂ) / (indentedRectBoundary (2 * (n : ℝ) * Real.pi) ε t *
            (Complex.exp (indentedRectBoundary (2 * (n : ℝ) * Real.pi) ε t) + 1) ^ (l.1 + 1))) =
        2 * (S : ℂ) / (Complex.I * (Real.pi : ℂ)) ^ (m - 1) *
          (((1 - 1 / (2 : ℝ) ^ m) * (riemannZeta (m : ℂ)).re -
            ∑' k : ℕ, 1 / (2 * (k : ℝ) + 2 * (n : ℝ) + 1) ^ m : ℝ) : ℂ)) :
    ∑ l : Fin m, w l = 0 := by
  simp_rw [eq_wCoeff_of_contour_sum_eq hm S w hw]
  rw [← sum_Icc_one_eq_fin m (wCoeff m S)]
  exact sum_wCoeff_eq_zero m hm S

private lemma two_mul_stdFactor_div_I_pi_pow {m : ℕ} (hm : 1 ≤ m) :
    2 * (stdFactor m : ℂ) / (Complex.I * (Real.pi : ℂ)) ^ (m - 1) =
      2 * (Real.Gamma (m : ℝ) : ℂ) /
        ((Real.pi : ℂ) ^ (m - 1) * Complex.I ^ (if m % 2 = 1 then 0 else 1)) := by
  have hGamma : Real.Gamma (m : ℝ) = ((m - 1).factorial : ℝ) := by
    rw [show (m : ℝ) = ((m - 1 : ℕ) : ℝ) + 1 by exact_mod_cast (by omega : m = (m - 1) + 1),
      Real.Gamma_nat_eq_factorial]
  have hpi0 : (Real.pi : ℂ) ^ (m - 1) ≠ 0 :=
    pow_ne_zero _ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  rcases Nat.even_or_odd' m with ⟨j, rfl | rfl⟩
  · obtain ⟨j₀, rfl⟩ : ∃ j₀, j = j₀ + 1 := ⟨j - 1, by omega⟩
    have hIpow : Complex.I ^ (2 * j₀ + 1) = (-1 : ℂ) ^ j₀ * Complex.I := by
      rw [pow_add, pow_mul, Complex.I_sq, pow_one]
    have hsign : (-1 : ℂ) ^ (j₀ + 1 + 1) = (-1 : ℂ) ^ j₀ := by rw [add_assoc, pow_add]; norm_num
    rw [ite_eq_right (by omega : (2 * (j₀ + 1)) % 2 ≠ 1), stdFactor_even (j₀ + 1), hGamma,
      pow_one, mul_pow, show 2 * (j₀ + 1) - 1 = 2 * j₀ + 1 by omega, hIpow]
    push_cast; rw [hsign]; field_simp [hpi0, Complex.I_ne_zero]
  · have hIpow : Complex.I ^ (2 * j) = (-1 : ℂ) ^ j := by rw [pow_mul, Complex.I_sq]
    rw [ite_eq_left (by omega : (2 * j + 1) % 2 = 1), stdFactor_odd j, hGamma, pow_zero, mul_one,
      Nat.add_sub_cancel, mul_pow]
    push_cast; rw [hIpow]; field_simp [hpi0]

/-- Corollary 3.1 (odd-harmonic form) for `wStd m` and `stdFactor m`. -/
theorem corollary_3_1_oddHarmonic {m n : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n) {ε : ℝ}
    (hε : 0 < ε) (hεpi : ε < Real.pi) :
    ∑ l ∈ Finset.Icc 1 m, ∫ t in (0 : ℝ)..4,
      deriv (indentedRectBoundary (2 * (n : ℝ) * Real.pi) ε) t •
        ((wStd m l : ℂ) / (indentedRectBoundary (2 * (n : ℝ) * Real.pi) ε t *
          (Complex.exp (indentedRectBoundary (2 * (n : ℝ) * Real.pi) ε t) + 1) ^ l)) =
      2 * (Real.Gamma (m : ℝ) : ℂ) /
        ((Real.pi : ℂ) ^ (m - 1) * Complex.I ^ (if m % 2 = 1 then 0 else 1)) *
        (Harmonic.oddHarmonic n (m : ℝ) : ℂ) := by
  simp_rw [wStd_def]
  rw [contour_sum_wCoeff_eq_oddHarmonic (by omega) hn hε hεpi (stdFactor m),
    two_mul_stdFactor_div_I_pi_pow (by omega)]

/-- Corollary 3.1: contour sum with standard weights `wStd m` evaluated in terms of $\Gamma(m)$
and $\zeta(m)$. -/
theorem corollary_3_1 {m n : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n) {ε : ℝ}
    (hε : 0 < ε) (hεpi : ε < Real.pi) :
    ∑ l ∈ Finset.Icc 1 m, ∫ t in (0 : ℝ)..4,
      deriv (indentedRectBoundary (2 * (n : ℝ) * Real.pi) ε) t •
        ((wStd m l : ℂ) / (indentedRectBoundary (2 * (n : ℝ) * Real.pi) ε t *
          (Complex.exp (indentedRectBoundary (2 * (n : ℝ) * Real.pi) ε t) + 1) ^ l)) =
      2 * (Real.Gamma (m : ℝ) : ℂ) /
        ((Real.pi : ℂ) ^ (m - 1) * Complex.I ^ (if m % 2 = 1 then 0 else 1)) *
        (((1 - 1 / (2 : ℝ) ^ m) * (riemannZeta (m : ℂ)).re -
          ∑' k : ℕ, 1 / (2 * (k : ℝ) + 2 * (n : ℝ) + 1) ^ m : ℝ) : ℂ) := by
  rw [corollary_3_1_oddHarmonic hm hn hε hεpi]
  congr 2; rw [Harmonic.tsum_one_div_two_mul_add_pow hm n]; ring

end LemmaThreeOneAndCorollary

/-! ### 4. Equation (22) and Lemma 2.1 Equations (2)–(3) -/

section EqTwentyTwoAndLemmaTwoOne

private lemma sum_wCoeff_mul_residue_exp_neg {m : ℕ} (hm : 1 ≤ m) (hodd : m % 2 = 1)
    (S : ℚ) (k : ℕ) :
    ∑ l ∈ Finset.Icc 1 m, (wCoeff m S l : ℂ) *
      TauCeti.Contour.residue (fun z ↦ 1 / (z * (Complex.exp (-z) + 1) ^ l)) (polePt k) =
      -((S : ℂ) / (polePt k) ^ m) := by
  have hfin : ∑ l ∈ Finset.Icc 1 m, (wCoeff m S l : ℂ) *
        TauCeti.Contour.residue (fun z ↦ 1 / (z * (Complex.exp (-z) + 1) ^ l)) (polePt k) =
      ∑ l : Fin m, ∑ i : Fin m, (-1 : ℂ) ^ i.1 *
        ((bCoeff (l.1 + 1) (i.1 + 1) * wCoeff m S (l.1 + 1) : ℚ) : ℂ) /
          (polePt k) ^ (i.1 + 1) := by
    rw [sum_Icc_one_eq_fin m (fun l ↦ (wCoeff m S l : ℂ) *
      TauCeti.Contour.residue (fun z ↦ 1 / (z * (Complex.exp (-z) + 1) ^ l)) (polePt k))]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [residue_inv_mul_exp_neg_add_one_pow (Nat.succ_pos l.1) k, Finset.mul_sum]
    have hfin_j : ∑ i : Fin m, (-1 : ℂ) ^ i.1 *
          ((bCoeff (l.1 + 1) (i.1 + 1) * wCoeff m S (l.1 + 1) : ℚ) : ℂ) / (polePt k) ^ (i.1 + 1) =
        ∑ j ∈ Finset.Icc 1 m, (wCoeff m S (l.1 + 1) : ℂ) *
          ((-1 : ℂ) ^ (j - 1) * (bCoeff (l.1 + 1) j : ℂ) / (polePt k) ^ j) := by
      rw [sum_Icc_one_eq_fin m (fun j ↦ (wCoeff m S (l.1 + 1) : ℂ) *
        ((-1 : ℂ) ^ (j - 1) * (bCoeff (l.1 + 1) j : ℂ) / (polePt k) ^ j))]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; simp only [Nat.add_sub_cancel]; push_cast; ring
    rw [hfin_j, show Finset.Icc 1 m = Finset.Icc 1 (l.1 + 1) ∪ Finset.Icc (l.1 + 2) m by
        ext j; simp only [Finset.mem_Icc, Finset.mem_union]; omega,
      Finset.sum_union (Finset.disjoint_left.mpr fun j hj1 hj2 ↦ by
        rw [Finset.mem_Icc] at hj1 hj2; omega)]
    have htail : ∑ j ∈ Finset.Icc (l.1 + 2) m, (wCoeff m S (l.1 + 1) : ℂ) *
        ((-1 : ℂ) ^ (j - 1) * (bCoeff (l.1 + 1) j : ℂ) / (polePt k) ^ j) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        rw [bCoeff_eq_zero_of_lt (by rw [Finset.mem_Icc] at hj; omega)]; simp
    rw [htail, add_zero]
  rw [hfin, Finset.sum_comm]
  have hswap : ∑ i : Fin m, ∑ l : Fin m, (-1 : ℂ) ^ i.1 *
        ((bCoeff (l.1 + 1) (i.1 + 1) * wCoeff m S (l.1 + 1) : ℚ) : ℂ) / (polePt k) ^ (i.1 + 1) =
      ∑ i : Fin m, ((-1 : ℂ) ^ i.1 / (polePt k) ^ (i.1 + 1)) *
        (((coeffMatrix m).mulVec (fun l : Fin m ↦ wCoeff m S (l.1 + 1)) i : ℚ) : ℂ) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.mulVec, dotProduct, Rat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ by rw [coeffMatrix_apply, Rat.cast_mul]; ring
  rw [hswap, coeffMatrix_mulVec_wCoeff]
  let imax : Fin m := ⟨m - 1, by omega⟩
  rw [Finset.sum_eq_single imax]
  · simp only [imax, show m - 1 + 1 = m by omega, ↓reduceIte, Rat.cast_neg]
    obtain ⟨j, hj⟩ : ∃ j, m - 1 = 2 * j := ⟨(m - 1) / 2, by omega⟩
    rw [hj, pow_mul]; norm_num; ring
  · intro i _ hi
    have hne : i.1 + 1 ≠ m := fun heq ↦ hi (Fin.ext (by change i.1 = m - 1; omega))
    dsimp only; rw [ite_eq_right hne, Rat.cast_zero, mul_zero]
  · intro hmem; exfalso; exact hmem (Finset.mem_univ imax)

/-- Sign-reversal contour identity (Section 3.2, Eq. 285) for odd $m \ge 3$. -/
theorem sum_wStd_residue_exp_neg {m n : ℕ} (hm : 3 ≤ m) (hodd : m % 2 = 1) (hn : 1 ≤ n)
    {ε : ℝ} (hε : 0 < ε) (hεpi : ε < Real.pi) :
    ∑ l ∈ Finset.Icc 1 m, ∫ t in (0 : ℝ)..4,
      deriv (indentedRectBoundary (2 * (n : ℝ) * Real.pi) ε) t •
        ((wStd m l : ℂ) / (indentedRectBoundary (2 * (n : ℝ) * Real.pi) ε t *
          (Complex.exp (-indentedRectBoundary (2 * (n : ℝ) * Real.pi) ε t) + 1) ^ l)) =
      - ∑ l ∈ Finset.Icc 1 m, ∫ t in (0 : ℝ)..4,
        deriv (indentedRectBoundary (2 * (n : ℝ) * Real.pi) ε) t •
          ((wStd m l : ℂ) / (indentedRectBoundary (2 * (n : ℝ) * Real.pi) ε t *
            (Complex.exp (indentedRectBoundary (2 * (n : ℝ) * Real.pi) ε t) + 1) ^ l)) := by
  have hlhs_term : ∀ l ∈ Finset.Icc 1 m, ∫ t in (0 : ℝ)..4,
      deriv (indentedRectBoundary (2 * (n : ℝ) * Real.pi) ε) t •
        ((wStd m l : ℂ) / (indentedRectBoundary (2 * (n : ℝ) * Real.pi) ε t *
          (Complex.exp (-indentedRectBoundary (2 * (n : ℝ) * Real.pi) ε t) + 1) ^ l)) =
      2 * (Real.pi : ℂ) * Complex.I * ∑ k ∈ Finset.range n,
        (wStd m l : ℂ) *
          TauCeti.Contour.residue (fun z ↦ 1 / (z * (Complex.exp (-z) + 1) ^ l)) (polePt k) :=
    fun l _ ↦
      integral_indentedRectBoundary_const_div_exp_neg_add_one_pow hn hε hεpi (wStd m l : ℂ) l
  rw [Finset.sum_congr rfl hlhs_term, ← Finset.mul_sum, Finset.sum_comm]
  have hlhs_sum : ∑ k ∈ Finset.range n, ∑ l ∈ Finset.Icc 1 m, (wStd m l : ℂ) *
        TauCeti.Contour.residue (fun z ↦ 1 / (z * (Complex.exp (-z) + 1) ^ l)) (polePt k) =
      ∑ k ∈ Finset.range n, -((stdFactor m : ℂ) / (polePt k) ^ m) :=
    Finset.sum_congr rfl fun k _ ↦ by
      simp_rw [wStd_def]; exact sum_wCoeff_mul_residue_exp_neg (by omega) hodd (stdFactor m) k
  rw [hlhs_sum, Finset.sum_neg_distrib, mul_neg]
  congr 1; simp_rw [wStd_def]
  rw [contour_sum_wCoeff_eq_oddHarmonic (by omega) hn hε hεpi (stdFactor m),
    two_pi_I_mul_sum_div_polePt_pow (by omega) n (stdFactor m : ℂ)]

private lemma intervalIntegrable_const_div_exp_add_one_pow {n : ℕ} (hn : 1 ≤ n) {ε : ℝ}
    (hε : 0 < ε) (hεpi : ε < Real.pi) (c : ℂ) (l : ℕ) :
    IntervalIntegrable (fun t ↦ deriv (indentedRectBoundary (2 * (n : ℝ) * Real.pi) ε) t •
      (c / (indentedRectBoundary (2 * (n : ℝ) * Real.pi) ε t *
        (Complex.exp (indentedRectBoundary (2 * (n : ℝ) * Real.pi) ε t) + 1) ^ l)))
      volume 0 4 := by
  have hc : ContinuousOn (fun z ↦ c / (z * (Complex.exp z + 1) ^ l))
      (indentedRectBoundary (2 * (n : ℝ) * Real.pi) ε '' Set.Icc 0 4) :=
    ((continuousOn_inv_mul_exp_add_one_pow hn hε hεpi l).const_mul c).congr
      fun _ _ ↦ (mul_one_div _ _).symm
  exact intervalIntegrable_indentedRectBoundary hc

private lemma intervalIntegrable_const_div_exp_neg_add_one_pow {n : ℕ} (hn : 1 ≤ n) {ε : ℝ}
    (hε : 0 < ε) (hεpi : ε < Real.pi) (c : ℂ) (l : ℕ) :
    IntervalIntegrable (fun t ↦ deriv (indentedRectBoundary (2 * (n : ℝ) * Real.pi) ε) t •
      (c / (indentedRectBoundary (2 * (n : ℝ) * Real.pi) ε t *
        (Complex.exp (-indentedRectBoundary (2 * (n : ℝ) * Real.pi) ε t) + 1) ^ l)))
      volume 0 4 := by
  have hc : ContinuousOn (fun z ↦ c / (z * (Complex.exp (-z) + 1) ^ l))
      (indentedRectBoundary (2 * (n : ℝ) * Real.pi) ε '' Set.Icc 0 4) :=
    ((continuousOn_inv_mul_exp_neg_add_one_pow hn hε hεpi l).const_mul c).congr
      fun _ _ ↦ (mul_one_div _ _).symm
  exact intervalIntegrable_indentedRectBoundary hc

/-- Contour form of Equation (22) for odd $m \ge 3$. -/
theorem eq_22_contour {m n : ℕ} (hm : 3 ≤ m) (hodd : m % 2 = 1) (hn : 1 ≤ n) {ε : ℝ}
    (hε : 0 < ε) (hεpi : ε < Real.pi) :
    ∑ l ∈ Finset.Icc 1 m, ∫ t in (0 : ℝ)..4,
      deriv (indentedRectBoundary (2 * (n : ℝ) * Real.pi) ε) t •
        ((wStd m l : ℂ) / (indentedRectBoundary (2 * (n : ℝ) * Real.pi) ε t *
          (Complex.exp (indentedRectBoundary (2 * (n : ℝ) * Real.pi) ε t) + 1) ^ l)) =
      (1 / 2 : ℂ) * ∑ l ∈ Finset.Icc 1 m, ∑ p ∈ Finset.range l, ∫ t in (0 : ℝ)..4,
        deriv (indentedRectBoundary (2 * (n : ℝ) * Real.pi) ε) t •
          ((1 - Complex.exp (indentedRectBoundary (2 * (n : ℝ) * Real.pi) ε t)) * (wStd m l : ℂ) *
            Complex.exp (indentedRectBoundary (2 * (n : ℝ) * Real.pi) ε t * p) /
            (indentedRectBoundary (2 * (n : ℝ) * Real.pi) ε t *
              (Complex.exp (indentedRectBoundary (2 * (n : ℝ) * Real.pi) ε t) + 1) ^ l)) := by
  let γ : ℝ → ℂ := indentedRectBoundary (2 * (n : ℝ) * Real.pi) ε
  have hint3 : ∀ l p : ℕ, IntervalIntegrable (fun t ↦ deriv γ t •
      ((1 - Complex.exp (γ t)) * (wStd m l : ℂ) * Complex.exp (γ t * p) /
        (γ t * (Complex.exp (γ t) + 1) ^ l))) volume 0 4 := fun l p ↦ by
    have hnum : ContinuousOn (fun z : ℂ ↦ (1 - Complex.exp z) * (wStd m l : ℂ) *
        Complex.exp (z * p)) (γ '' Set.Icc 0 4) := by fun_prop
    exact intervalIntegrable_indentedRectBoundary
      ((hnum.mul (continuousOn_inv_mul_exp_add_one_pow hn hε hεpi l)).congr
        fun _ _ ↦ by rw [Pi.mul_apply, mul_one_div])
  have hpt : ∀ (l : ℕ) (z : ℂ),
      (wStd m l : ℂ) / (z * (Complex.exp z + 1) ^ l) -
        (wStd m l : ℂ) / (z * (Complex.exp (-z) + 1) ^ l) =
      ∑ p ∈ Finset.range l,
        (1 - Complex.exp z) * (wStd m l : ℂ) * Complex.exp (z * p) /
          (z * (Complex.exp z + 1) ^ l) := by
    intro l z
    have hexp_neg : Complex.exp (-z) + 1 = (Complex.exp z)⁻¹ * (Complex.exp z + 1) := by
      rw [Complex.exp_neg, mul_add, mul_one, inv_mul_cancel₀ (Complex.exp_ne_zero z), add_comm]
    have hpow_neg : 1 / (z * (Complex.exp (-z) + 1) ^ l) =
        Complex.exp z ^ l / (z * (Complex.exp z + 1) ^ l) := by
      rw [hexp_neg, mul_pow, one_div, mul_inv, mul_inv, inv_pow, inv_inv, div_eq_mul_inv]; ring
    have hgeom : (1 - Complex.exp z) * ∑ p ∈ Finset.range l, Complex.exp (z * p) =
        1 - Complex.exp z ^ l := by
      have hsum_eq : ∑ p ∈ Finset.range l, Complex.exp (z * p) =
          ∑ p ∈ Finset.range l, Complex.exp z ^ p :=
        Finset.sum_congr rfl fun p _ ↦ by rw [mul_comm z (p : ℂ), Complex.exp_nat_mul]
      rw [hsum_eq]; linear_combination -(geom_sum_mul (Complex.exp z) l)
    have hterm_l : (wStd m l : ℂ) / (z * (Complex.exp (-z) + 1) ^ l) =
        (wStd m l : ℂ) * Complex.exp z ^ l / (z * (Complex.exp z + 1) ^ l) := by
      rw [← mul_one_div (wStd m l : ℂ), hpow_neg]; ring
    rw [hterm_l, ← sub_div, ← mul_one_sub (wStd m l : ℂ), ← hgeom, Finset.mul_sum,
      Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun p _ ↦ by ring
  have hsum_eq :
      (∑ l ∈ Finset.Icc 1 m, ∫ t in (0 : ℝ)..4, deriv γ t •
        ((wStd m l : ℂ) / (γ t * (Complex.exp (γ t) + 1) ^ l))) -
      (∑ l ∈ Finset.Icc 1 m, ∫ t in (0 : ℝ)..4, deriv γ t •
        ((wStd m l : ℂ) / (γ t * (Complex.exp (-γ t) + 1) ^ l))) =
      ∑ l ∈ Finset.Icc 1 m, ∑ p ∈ Finset.range l, ∫ t in (0 : ℝ)..4, deriv γ t •
        ((1 - Complex.exp (γ t)) * (wStd m l : ℂ) * Complex.exp (γ t * p) /
          (γ t * (Complex.exp (γ t) + 1) ^ l)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hdiff_fn : (fun t ↦ deriv γ t • ((wStd m l : ℂ) / (γ t * (Complex.exp (γ t) + 1) ^ l)) -
        deriv γ t • ((wStd m l : ℂ) / (γ t * (Complex.exp (-γ t) + 1) ^ l))) =
        fun t ↦ ∑ p ∈ Finset.range l, deriv γ t •
          ((1 - Complex.exp (γ t)) * (wStd m l : ℂ) * Complex.exp (γ t * p) /
            (γ t * (Complex.exp (γ t) + 1) ^ l)) := funext fun t ↦ by
      rw [← smul_sub, hpt l (γ t), Finset.smul_sum]
    rw [← intervalIntegral.integral_sub
        (intervalIntegrable_const_div_exp_add_one_pow hn hε hεpi (wStd m l : ℂ) l)
        (intervalIntegrable_const_div_exp_neg_add_one_pow hn hε hεpi (wStd m l : ℂ) l),
      hdiff_fn]
    exact intervalIntegral_finset_sum (Finset.range l) fun p _ ↦ hint3 l p
  have hneg := sum_wStd_residue_exp_neg hm hodd hn hε hεpi
  change (∑ l ∈ Finset.Icc 1 m, ∫ t in (0 : ℝ)..4, deriv γ t •
      ((wStd m l : ℂ) / (γ t * (Complex.exp (-γ t) + 1) ^ l))) =
    - ∑ l ∈ Finset.Icc 1 m, ∫ t in (0 : ℝ)..4, deriv γ t •
      ((wStd m l : ℂ) / (γ t * (Complex.exp (γ t) + 1) ^ l)) at hneg
  rw [hneg, sub_neg_eq_add] at hsum_eq
  linear_combination (1 / 2 : ℂ) * hsum_eq

/-- Partial fraction decomposition (Eq. 5 for $m = 3$) of $e^z(e^z - 1) / (e^z + 1)^3$. -/
theorem zeta_three_partial_fraction (z : ℂ) :
    Complex.exp z * (Complex.exp z - 1) / (Complex.exp z + 1) ^ 3 =
      ∑ l ∈ Finset.Icc 1 3, (wStd 3 l : ℂ) / (Complex.exp z + 1) ^ l := by
  rw [show Finset.Icc 1 3 = {1, 2, 3} by decide, Finset.sum_insert (by decide),
    Finset.sum_pair (by decide)]
  obtain ⟨h1, h2, h3⟩ := wStd_three_eq
  rw [h1, h2, h3]; push_cast
  by_cases h : Complex.exp z + 1 = 0
  · simp [h]
  · field_simp [h]; ring

/-- Residue-sum representation (Eq. 3, first equality) for Lemma 2.1. -/
theorem lemma_2_1_eq_3_residue_sum {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε)
    (hεpi : ε < Real.pi) :
    ∫ t in (0 : ℝ)..4,
      deriv (indentedRectBoundary (2 * (n : ℝ) * Real.pi) ε) t •
        (Complex.exp (indentedRectBoundary (2 * (n : ℝ) * Real.pi) ε t) *
          (Complex.exp (indentedRectBoundary (2 * (n : ℝ) * Real.pi) ε t) - 1) /
          ((Complex.exp (indentedRectBoundary (2 * (n : ℝ) * Real.pi) ε t) + 1) ^ 3 *
            indentedRectBoundary (2 * (n : ℝ) * Real.pi) ε t)) =
      2 * (Real.pi : ℂ) * Complex.I * ∑ k ∈ Finset.range n,
        TauCeti.Contour.residue (fun z ↦ Complex.exp z * (Complex.exp z - 1) /
          ((Complex.exp z + 1) ^ 3 * z)) (polePt k) := by
  have hf : DifferentiableOn ℂ
      (fun z ↦ Complex.exp z * (Complex.exp z - 1) / ((Complex.exp z + 1) ^ 3 * z))
      (indentedDomain (2 * (n : ℝ) * Real.pi) ε \ (poleFinset n : Set ℂ)) := fun z hz ↦
    have hden : (Complex.exp z + 1) ^ 3 * z ≠ 0 :=
      mul_ne_zero (pow_ne_zero 3 (exp_add_one_ne_zero_of_mem_indentedDomain_sdiff hz))
        (ne_zero_of_mem_indentedDomain hε hz.1)
    (by fun_prop (disch := exact hden) : DifferentiableAt ℂ
      (fun w : ℂ ↦ Complex.exp w * (Complex.exp w - 1) /
        ((Complex.exp w + 1) ^ 3 * w)) z).differentiableWithinAt
  have hres := classicalResidueTheorem_indentedRectBoundary hε (eps_lt_two_mul_pi hn hεpi)
    (poleFinset_subset_openRect hε hεpi) hf (fun _ _ ↦ by fun_prop)
  rw [hres, poleFinset_def, Finset.sum_image (fun k₁ _ k₂ _ h ↦ polePt_injective h)]

/-- Equation (3) of Lemma 2.1: contour integral equals
$\frac{4}{\pi^2}\sum_{k=0}^{n-1}(2k+1)^{-3}$. -/
theorem lemma_2_1_eq_3 {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε) (hεpi : ε < Real.pi) :
    ∫ t in (0 : ℝ)..4,
      deriv (indentedRectBoundary (2 * (n : ℝ) * Real.pi) ε) t •
        (Complex.exp (indentedRectBoundary (2 * (n : ℝ) * Real.pi) ε t) *
          (Complex.exp (indentedRectBoundary (2 * (n : ℝ) * Real.pi) ε t) - 1) /
          ((Complex.exp (indentedRectBoundary (2 * (n : ℝ) * Real.pi) ε t) + 1) ^ 3 *
            indentedRectBoundary (2 * (n : ℝ) * Real.pi) ε t)) =
      (4 / (Real.pi : ℂ) ^ 2) *
        ((∑ k ∈ Finset.range n, 1 / (2 * (k : ℝ) + 1) ^ 3 : ℝ) : ℂ) := by
  let γ : ℝ → ℂ := indentedRectBoundary (2 * (n : ℝ) * Real.pi) ε
  have hintegrand : ∀ z : ℂ,
      Complex.exp z * (Complex.exp z - 1) / ((Complex.exp z + 1) ^ 3 * z) =
        ∑ l ∈ Finset.Icc 1 3, (wStd 3 l : ℂ) / (z * (Complex.exp z + 1) ^ l) := fun z ↦ by
    rw [← div_div, zeta_three_partial_fraction z, Finset.sum_div]
    refine Finset.sum_congr rfl fun l _ ↦ by rw [div_div, mul_comm ((Complex.exp z + 1) ^ l) z]
  have hcongr : ∫ t in (0 : ℝ)..4,
        deriv γ t • (Complex.exp (γ t) * (Complex.exp (γ t) - 1) /
          ((Complex.exp (γ t) + 1) ^ 3 * γ t)) =
      ∑ l ∈ Finset.Icc 1 3, ∫ t in (0 : ℝ)..4,
        deriv γ t • ((wStd 3 l : ℂ) / (γ t * (Complex.exp (γ t) + 1) ^ l)) := by
    simp_rw [hintegrand, Finset.smul_sum]
    exact intervalIntegral_finset_sum (Finset.Icc 1 3) fun l _ ↦
      intervalIntegrable_const_div_exp_add_one_pow hn hε hεpi (wStd 3 l : ℂ) l
  have hGamma3 : (Real.Gamma ((3 : ℕ) : ℝ) : ℂ) = 2 := by
    rw [show ((3 : ℕ) : ℝ) = ((2 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial 2]
    norm_num [Nat.factorial]
  rw [hcongr, corollary_3_1_oddHarmonic (by decide) hn hε hεpi, hGamma3,
    Harmonic.oddHarmonic_natCast_eq_sum_range]
  simp only [show (3 : ℕ) % 2 = 1 by decide, ↓reduceIte, pow_zero, mul_one,
    show (3 : ℕ) - 1 = 2 by decide]
  ring

/-- Equation (2) of Lemma 2.1: partial-sum representation
$\sum_{k=0}^{n-1} \frac{1}{(2k+1)^3}
  = \frac{\pi^2}{4}\int_{\gamma_n} \frac{e^z(e^z-1)}{(e^z+1)^3 z}\,dz$. -/
theorem lemma_2_1_eq_2 {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε) (hεpi : ε < Real.pi) :
    ((∑ k ∈ Finset.range n, 1 / (2 * (k : ℝ) + 1) ^ 3 : ℝ) : ℂ) =
      ((Real.pi ^ 2 / 4 : ℝ) : ℂ) *
        ∫ t in (0 : ℝ)..4,
          deriv (indentedRectBoundary (2 * (n : ℝ) * Real.pi) ε) t •
            (Complex.exp (indentedRectBoundary (2 * (n : ℝ) * Real.pi) ε t) *
              (Complex.exp (indentedRectBoundary (2 * (n : ℝ) * Real.pi) ε t) - 1) /
              ((Complex.exp (indentedRectBoundary (2 * (n : ℝ) * Real.pi) ε t) + 1) ^ 3 *
                indentedRectBoundary (2 * (n : ℝ) * Real.pi) ε t)) := by
  rw [lemma_2_1_eq_3 hn hε hεpi]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast; field_simp [hpi]

end EqTwentyTwoAndLemmaTwoOne

end Papers.arxiv_2308_12521

end
