module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masato Kobayashi, "Applications of
   Ramanujan's work on Eisenstein series", arXiv:2304.13978 (v1),
   https://arxiv.org/abs/2304.13978. Original paper copyright (c) 2023 Masato Kobayashi,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md. -/

public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
public import Papers.arxiv_2304_13978.LambertMoments

import PaperLib.NumberTheory.ModularForms.EllipticModulus
import PaperLib.NumberTheory.ModularForms.JacobiTheta.JacobiIdentity
import PaperLib.NumberTheory.ModularForms.QuasiModular
import Mathlib.Analysis.Complex.LocallyUniformLimit
import TauCeti.NumberTheory.ModularForms.Degeneracy

/-!
# Hahn–Kobayashi Alternating Lambert Moments and CM Values

This module continues `Papers/arxiv-2304.13978/LambertMoments.lean`, formalizing Theorem
`\label{tr}` and Corollary `\label{t5}` in Section 2.4 (`main.tex` lines 1859–2005) of Masato
Kobayashi, *Applications of Ramanujan's work on Eisenstein series* (`arXiv:2304.13978v1`), under
standard Lean axioms inside `namespace Papers.«arxiv-2304.13978»`:

* **Explicit formulas and weighted-homogeneous polynomiality for $\widetilde{\Phi}_{r,s}$**
  (Theorem `\label{tr}`): the six identities `altRamanujanPhi_one_two` through
  `altRamanujanPhi_two_seven` (summarized in `altRamanujanPhi_examples`) and general
  weighted-homogeneous rational polynomiality in $(\mathcal{P}, \mathcal{E}, \mathcal{Q},
  \mathcal{R})$ for $1 \le r \le s$ with `Odd (r + s)` (`exists_mvPolynomial_altRamanujanPhi`).
* **CM evaluations and Corollary `\label{t5}`**: exact evaluations of $P, Q, R$ and
  $\mathcal{P}, \mathcal{E}, \mathcal{Q}, \mathcal{R}$ at $e^{-2\pi}$ and $-e^{-\pi}$,
  $\widetilde{\Phi}_{0,1}, \widetilde{\Phi}_{0,5}, \widetilde{\Phi}_{1,6}, \widetilde{\Phi}_{2,7}$
  at $-e^{-\pi}$ (`altRamanujanPhi_cor_t5`), weight-$10$/$14$ Eisenstein identities
  $E_{10} = QR$ and $E_{14} = Q^2 R$, and $\widetilde{\Phi}_{0,9}(-e^{-\pi}) = -31/8$,
  $\widetilde{\Phi}_{0,13}(-e^{-\pi}) = -5461/8$.

See `Papers/arxiv-2304.13978/Section24Counterexamples.lean` for the Section 2.4 counterexamples.
-/

public section

noncomputable section

namespace Papers.arxiv_2304_13978

open Complex Filter Metric UpperHalfPlane ModularForm QSeries
open scoped MatrixGroups ModularForm Topology

/-! ### 1. Explicit Formulas and Polynomiality for $\widetilde{\Phi}_{r,s}$ -/

private lemma altRamanujanPhi_zero_one {q : ℂ} (hq : ‖q‖ < 1) :
    altRamanujanPhi 0 1 q = (hahnP q - 1) / 8 := by
  have hP := hahnP_eq_one_add_tsum hq
  rw [altRamanujanPhi_apply]; simp only [Nat.sub_zero, pow_zero, one_mul]
  linear_combination -(1 / 8 : ℂ) * hP

private lemma altRamanujanPhi_zero_three {q : ℂ} (hq : ‖q‖ < 1) :
    altRamanujanPhi 0 3 q = (1 - hahnQ q) / 16 := by
  have hQ := hahnQ_eq_one_sub_tsum hq
  rw [altRamanujanPhi_apply]; simp only [Nat.sub_zero, pow_zero, one_mul]
  linear_combination (1 / 16 : ℂ) * hQ

private lemma altRamanujanPhi_zero_five {q : ℂ} (hq : ‖q‖ < 1) :
    altRamanujanPhi 0 5 q = (hahnR q - 1) / 8 := by
  have hR := hahnR_eq_one_add_tsum hq
  rw [altRamanujanPhi_apply]; simp only [Nat.sub_zero, pow_zero, one_mul]
  linear_combination -(1 / 8 : ℂ) * hR

/-- Alternating Lambert-moment identity $32 \widetilde{\Phi}_{1, 2}(q) =
\mathcal{P}(q)^2 - \mathcal{Q}(q)$ on $\lVert q \rVert < 1$. -/
theorem altRamanujanPhi_one_two {q : ℂ} (hq : ‖q‖ < 1) :
    32 * altRamanujanPhi 1 2 q = hahnP q ^ 2 - hahnQ q := by
  have h1 := mul_deriv_altRamanujanPhi 0 1 hq
  rw [arxiv_2304_13978.deriv_eq_of_eq_on_ball hq (fun _ hw ↦ altRamanujanPhi_zero_one hw),
    deriv_div_const, deriv_sub_const] at h1
  linear_combination 32 * h1.symm + 4 * mul_deriv_hahnP hq

/-- Alternating Lambert-moment identity $16 \widetilde{\Phi}_{1, 4}(q) =
-\mathcal{P}(q) \mathcal{Q}(q) + \mathcal{R}(q)$ on $\lVert q \rVert < 1$. -/
theorem altRamanujanPhi_one_four {q : ℂ} (hq : ‖q‖ < 1) :
    16 * altRamanujanPhi 1 4 q = -hahnP q * hahnQ q + hahnR q := by
  have h1 := mul_deriv_altRamanujanPhi 0 3 hq
  rw [arxiv_2304_13978.deriv_eq_of_eq_on_ball hq (fun _ hw ↦ altRamanujanPhi_zero_three hw),
    deriv_div_const, deriv_const_sub] at h1
  linear_combination 16 * h1.symm - mul_deriv_hahnQ hq - hahnR_eq_hahnE_mul_hahnQ hq

/-- Alternating Lambert-moment identity $16 \widetilde{\Phi}_{1, 6}(q) =
3 \mathcal{P}(q) \mathcal{R}(q) - \mathcal{Q}(q)^2 - 2 \mathcal{E}(q) \mathcal{R}(q)$ on
$\lVert q \rVert < 1$. -/
theorem altRamanujanPhi_one_six {q : ℂ} (hq : ‖q‖ < 1) :
    16 * altRamanujanPhi 1 6 q =
      3 * hahnP q * hahnR q - hahnQ q ^ 2 - 2 * hahnE q * hahnR q := by
  have h1 := mul_deriv_altRamanujanPhi 0 5 hq
  rw [arxiv_2304_13978.deriv_eq_of_eq_on_ball hq (fun _ hw ↦ altRamanujanPhi_zero_five hw),
    deriv_div_const, deriv_sub_const] at h1
  linear_combination 16 * h1.symm + (1 / 4 : ℂ) * eight_mul_q_mul_deriv_hahnR hq

/-- Alternating Lambert-moment identity $64 \widetilde{\Phi}_{2, 3}(q) =
\mathcal{P}(q)^3 - 3 \mathcal{P}(q) \mathcal{Q}(q) + 2 \mathcal{R}(q)$ on
$\lVert q \rVert < 1$. -/
theorem altRamanujanPhi_two_three {q : ℂ} (hq : ‖q‖ < 1) :
    64 * altRamanujanPhi 2 3 q =
      hahnP q ^ 3 - 3 * hahnP q * hahnQ q + 2 * hahnR q := by
  have h1 := mul_deriv_altRamanujanPhi 1 2 hq
  have hd : HasDerivAt (fun w : ℂ ↦ (hahnP w ^ 2 - hahnQ w) / 32)
      ((2 * hahnP q ^ (2 - 1) * deriv hahnP q - deriv hahnQ q) / 32) q :=
    (((differentiableAt_hahnP hq).hasDerivAt.pow 2).sub
      (differentiableAt_hahnQ hq).hasDerivAt).div_const 32
  rw [arxiv_2304_13978.deriv_eq_of_eq_on_ball
    (g := fun w : ℂ ↦ (hahnP w ^ 2 - hahnQ w) / 32) hq
    (fun _ hw ↦ by linear_combination (1 / 32 : ℂ) * altRamanujanPhi_one_two hw), hd.deriv] at h1
  linear_combination 64 * h1.symm + 4 * hahnP q * mul_deriv_hahnP hq - 2 * mul_deriv_hahnQ hq -
    2 * hahnR_eq_hahnE_mul_hahnQ hq

/-- Alternating Lambert-moment identity $64 \widetilde{\Phi}_{2, 5}(q) =
-5 \mathcal{P}(q)^2 \mathcal{Q}(q) - \mathcal{Q}(q)^2 + 10 \mathcal{P}(q) \mathcal{R}(q) -
4 \mathcal{E}(q) \mathcal{R}(q)$ on $\lVert q \rVert < 1$. -/
theorem altRamanujanPhi_two_five {q : ℂ} (hq : ‖q‖ < 1) :
    64 * altRamanujanPhi 2 5 q =
      -5 * hahnP q ^ 2 * hahnQ q - hahnQ q ^ 2 + 10 * hahnP q * hahnR q -
        4 * hahnE q * hahnR q := by
  have h1 := mul_deriv_altRamanujanPhi 1 4 hq
  have hd : HasDerivAt (fun w : ℂ ↦ (-hahnP w * hahnQ w + hahnR w) / 16)
      ((-deriv hahnP q * hahnQ q + -hahnP q * deriv hahnQ q + deriv hahnR q) / 16) q :=
    ((((differentiableAt_hahnP hq).hasDerivAt.neg).mul
      (differentiableAt_hahnQ hq).hasDerivAt).add
      (differentiableAt_hahnR hq).hasDerivAt).div_const 16
  rw [arxiv_2304_13978.deriv_eq_of_eq_on_ball
    (g := fun w : ℂ ↦ (-hahnP w * hahnQ w + hahnR w) / 16) hq
    (fun _ hw ↦ by linear_combination (1 / 16 : ℂ) * altRamanujanPhi_one_four hw), hd.deriv] at h1
  linear_combination 64 * h1.symm - 4 * hahnQ q * mul_deriv_hahnP hq -
    4 * hahnP q * mul_deriv_hahnQ hq + (1 / 2 : ℂ) * eight_mul_q_mul_deriv_hahnR hq -
    4 * hahnP q * hahnR_eq_hahnE_mul_hahnQ hq

/-- Alternating Lambert-moment identity $64 \widetilde{\Phi}_{2, 7}(q) =
21 \mathcal{P}(q)^2 \mathcal{R}(q) + 13 \mathcal{Q}(q) \mathcal{R}(q) -
14 \mathcal{P}(q) \mathcal{Q}(q)^2 - 28 \mathcal{P}(q) \mathcal{E}(q) \mathcal{R}(q) +
8 \mathcal{E}(q)^2 \mathcal{R}(q)$ on $\lVert q \rVert < 1$. -/
theorem altRamanujanPhi_two_seven {q : ℂ} (hq : ‖q‖ < 1) :
    64 * altRamanujanPhi 2 7 q =
      21 * hahnP q ^ 2 * hahnR q + 13 * hahnQ q * hahnR q - 14 * hahnP q * hahnQ q ^ 2 -
        28 * hahnP q * hahnE q * hahnR q + 8 * hahnE q ^ 2 * hahnR q := by
  have h1 := mul_deriv_altRamanujanPhi 1 6 hq
  have hd : HasDerivAt
      (fun w : ℂ ↦ (3 * hahnP w * hahnR w - hahnQ w ^ 2 - 2 * hahnE w * hahnR w) / 16)
      (((3 * deriv hahnP q * hahnR q + 3 * hahnP q * deriv hahnR q -
        2 * hahnQ q ^ (2 - 1) * deriv hahnQ q) -
        (2 * deriv hahnE q * hahnR q + 2 * hahnE q * deriv hahnR q)) / 16) q :=
    ((((((differentiableAt_hahnP hq).hasDerivAt.const_mul 3).mul
        (differentiableAt_hahnR hq).hasDerivAt).sub
        ((differentiableAt_hahnQ hq).hasDerivAt.pow 2)).sub
      (((differentiableAt_hahnE hq).hasDerivAt.const_mul 2).mul
        (differentiableAt_hahnR hq).hasDerivAt)).div_const 16)
  rw [arxiv_2304_13978.deriv_eq_of_eq_on_ball
    (g := fun w : ℂ ↦ (3 * hahnP w * hahnR w - hahnQ w ^ 2 - 2 * hahnE w * hahnR w) / 16) hq
    (fun _ hw ↦ by linear_combination (1 / 16 : ℂ) * altRamanujanPhi_one_six hw), hd.deriv] at h1
  linear_combination 64 * h1.symm + 12 * hahnR q * mul_deriv_hahnP hq +
    ((3 / 2 : ℂ) * hahnP q - hahnE q) * eight_mul_q_mul_deriv_hahnR hq -
    8 * hahnQ q * mul_deriv_hahnQ hq - 8 * hahnR q * mul_deriv_hahnE hq -
    12 * hahnQ q * hahnR_eq_hahnE_mul_hahnQ hq

/-- Summary of the six explicit alternating Lambert-moment polynomial identities on
$\lVert q \rVert < 1$. -/
theorem altRamanujanPhi_examples {q : ℂ} (hq : ‖q‖ < 1) :
    32 * altRamanujanPhi 1 2 q = hahnP q ^ 2 - hahnQ q ∧
      16 * altRamanujanPhi 1 4 q = -hahnP q * hahnQ q + hahnR q ∧
      16 * altRamanujanPhi 1 6 q =
        3 * hahnP q * hahnR q - hahnQ q ^ 2 - 2 * hahnE q * hahnR q ∧
      64 * altRamanujanPhi 2 3 q =
        hahnP q ^ 3 - 3 * hahnP q * hahnQ q + 2 * hahnR q ∧
      64 * altRamanujanPhi 2 5 q =
        -5 * hahnP q ^ 2 * hahnQ q - hahnQ q ^ 2 + 10 * hahnP q * hahnR q -
          4 * hahnE q * hahnR q ∧
      64 * altRamanujanPhi 2 7 q =
        21 * hahnP q ^ 2 * hahnR q + 13 * hahnQ q * hahnR q - 14 * hahnP q * hahnQ q ^ 2 -
          28 * hahnP q * hahnE q * hahnR q + 8 * hahnE q ^ 2 * hahnR q :=
  ⟨altRamanujanPhi_one_two hq, altRamanujanPhi_one_four hq, altRamanujanPhi_one_six hq,
    altRamanujanPhi_two_three hq, altRamanujanPhi_two_five hq, altRamanujanPhi_two_seven hq⟩

/-- Weighted-homogeneous polynomiality of $\widetilde{\Phi}_{r, s}$: for every $1 \le r \le s$ with
$r + s$ odd, there exists a rational polynomial $K$ in
$(\mathcal{P}, \mathcal{E}, \mathcal{Q}, \mathcal{R})$ weighted-homogeneous of degree $r + s + 1$
with respect to weights $(2, 2, 4, 6)$ representing $\widetilde{\Phi}_{r, s}$ on
$\lVert q \rVert < 1$. -/
theorem exists_mvPolynomial_altRamanujanPhi {r s : ℕ} (hr : 1 ≤ r) (hrs : r ≤ s)
    (hodd : Odd (r + s)) :
    ∃ K : MvPolynomial (Fin 4) ℚ,
      MvPolynomial.IsWeightedHomogeneous (![2, 2, 4, 6] : Fin 4 → ℕ) K (r + s + 1) ∧
      ∀ q : ℂ, ‖q‖ < 1 →
        altRamanujanPhi r s q =
          MvPolynomial.aeval ![hahnP q, hahnE q, hahnQ q, hahnR q] K := by
  obtain ⟨F, hFwh, hFeval⟩ := exists_mvPolynomial_ramanujanPhi hr hrs hodd
  let sub1 : Fin 3 → MvPolynomial (Fin 4) ℚ :=
    ![MvPolynomial.C 3 * MvPolynomial.X 0 - MvPolynomial.C 2 * MvPolynomial.X 1,
      MvPolynomial.C 4 * MvPolynomial.X 1 ^ 2 - MvPolynomial.C 3 * MvPolynomial.X 2,
      MvPolynomial.C (-8) * MvPolynomial.X 1 ^ 3 + MvPolynomial.C 9 * MvPolynomial.X 3]
  let sub2 : Fin 3 → MvPolynomial (Fin 4) ℚ :=
    ![MvPolynomial.C (1 / 2 : ℚ) * (MvPolynomial.C 3 * MvPolynomial.X 0 - MvPolynomial.X 1),
      MvPolynomial.C (1 / 4 : ℚ) * (MvPolynomial.X 1 ^ 2 + MvPolynomial.C 3 * MvPolynomial.X 2),
      MvPolynomial.C (1 / 8 : ℚ) * (MvPolynomial.C 9 * MvPolynomial.X 3 - MvPolynomial.X 1 ^ 3)]
  have hX := MvPolynomial.isWeightedHomogeneous_X ℚ (![2, 2, 4, 6] : Fin 4 → ℕ)
  have hsub1_wh : ∀ i : Fin 3, MvPolynomial.IsWeightedHomogeneous (![2, 2, 4, 6] : Fin 4 → ℕ)
      (sub1 i) ((![2, 4, 6] : Fin 3 → ℕ) i) := fun i ↦ by
    fin_cases i
    · exact ((hX 0).C_mul 3).sub ((hX 1).C_mul 2)
    · exact (((hX 1).pow 2).C_mul 4).sub ((hX 2).C_mul 3)
    · exact (((hX 1).pow 3).C_mul (-8)).add ((hX 3).C_mul 9)
  have hsub2_wh : ∀ i : Fin 3, MvPolynomial.IsWeightedHomogeneous (![2, 2, 4, 6] : Fin 4 → ℕ)
      (sub2 i) ((![2, 4, 6] : Fin 3 → ℕ) i) := fun i ↦ by
    fin_cases i
    · exact (((hX 0).C_mul 3).sub (hX 1)).C_mul (1 / 2 : ℚ)
    · exact (((hX 1).pow 2).add ((hX 2).C_mul 3)).C_mul (1 / 4 : ℚ)
    · exact (((hX 3).C_mul 9).sub ((hX 1).pow 3)).C_mul (1 / 8 : ℚ)
  let K : MvPolynomial (Fin 4) ℚ :=
    MvPolynomial.aeval sub1 F - MvPolynomial.C ((2 : ℚ) ^ (s + 1)) * MvPolynomial.aeval sub2 F
  refine ⟨K, (arxiv_2304_13978.isWeightedHomogeneous_aeval_hom hsub1_wh hFwh).sub
      ((arxiv_2304_13978.isWeightedHomogeneous_aeval_hom hsub2_wh hFwh).C_mul _),
    fun q hq ↦ ?_⟩
  have hq2 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero
  rw [altRamanujanPhi_eq_ramanujanPhi_sub hrs hq, hFeval q hq, hFeval (q ^ 2) hq2]
  have h1 : MvPolynomial.aeval ![hahnP q, hahnE q, hahnQ q, hahnR q] (MvPolynomial.aeval sub1 F) =
      MvPolynomial.aeval ![ramanujanP q, ramanujanQ q, ramanujanR q] F := by
    have hpt := congrFun (congrArg DFunLike.coe (MvPolynomial.comp_aeval sub1
      (MvPolynomial.aeval ![hahnP q, hahnE q, hahnQ q, hahnR q]))) F
    simpa only [AlgHom.comp_apply, show (fun i : Fin 3 ↦
      MvPolynomial.aeval ![hahnP q, hahnE q, hahnQ q, hahnR q] (sub1 i)) =
      ![ramanujanP q, ramanujanQ q, ramanujanR q] from by
        ext i; fin_cases i
        · simp [sub1, ramanujanP_eq_three_mul_hahnP_sub_two_mul_hahnE hq]
        · simp [sub1, ramanujanQ_eq_four_mul_hahnE_sq_sub_three_mul_hahnQ hq]
        · simp [sub1, ramanujanR_eq_neg_eight_mul_hahnE_cube_add_nine_mul_hahnR hq]] using hpt
  have h2 : MvPolynomial.aeval ![hahnP q, hahnE q, hahnQ q, hahnR q] (MvPolynomial.aeval sub2 F) =
      MvPolynomial.aeval ![ramanujanP (q ^ 2), ramanujanQ (q ^ 2), ramanujanR (q ^ 2)] F := by
    have hpt := congrFun (congrArg DFunLike.coe (MvPolynomial.comp_aeval sub2
      (MvPolynomial.aeval ![hahnP q, hahnE q, hahnQ q, hahnR q]))) F
    simpa only [AlgHom.comp_apply, show (fun i : Fin 3 ↦
      MvPolynomial.aeval ![hahnP q, hahnE q, hahnQ q, hahnR q] (sub2 i)) =
      ![ramanujanP (q ^ 2), ramanujanQ (q ^ 2), ramanujanR (q ^ 2)] from by
        ext i; fin_cases i
        · simp [sub2, ramanujanP_sq_arg_eq hq]; ring
        · simp [sub2, ramanujanQ_sq_arg_eq hq]; ring
        · simp [sub2, ramanujanR_sq_arg_eq hq]; ring] using hpt
  simp only [K, map_sub, map_mul, h1, h2, map_pow, map_ofNat]

/-! ### 2. Classical Evaluations at $e^{-2\pi}$ and $-e^{-\pi}$ and Weight-$10$/$14$ Identities -/

private lemma norm_exp_neg_pi_lt_one : ‖(-Real.exp (-Real.pi) : ℂ)‖ < 1 := by
  rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_lt_one_iff]
  linarith [Real.pi_pos]

private lemma norm_exp_neg_two_pi_lt_one : ‖(Real.exp (-2 * Real.pi) : ℂ)‖ < 1 := by
  rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_lt_one_iff]
  linarith [Real.pi_pos]

private lemma neg_exp_neg_pi_sq :
    ((-Real.exp (-Real.pi) : ℂ)) ^ 2 = (Real.exp (-2 * Real.pi) : ℂ) := by
  rw [neg_sq, ← Complex.ofReal_pow, ← Real.exp_nat_mul]; congr 2; ring

private lemma qParam_one_I :
    Function.Periodic.qParam 1 (UpperHalfPlane.I : ℂ) = (Real.exp (-2 * Real.pi) : ℂ) := by
  simp only [Function.Periodic.qParam, Complex.ofReal_one, div_one, UpperHalfPlane.coe_I]
  rw [show 2 * (Real.pi : ℂ) * Complex.I * Complex.I = ((-2 * Real.pi : ℝ) : ℂ) by
    rw [mul_assoc, Complex.I_mul_I]; push_cast; ring, Complex.ofReal_exp]

private def tauHalf : ℍ := ⟨(1 + Complex.I) / 2, by simp⟩

private lemma qParam_one_tauHalf :
    Function.Periodic.qParam 1 (tauHalf : ℂ) = (-Real.exp (-Real.pi) : ℂ) := by
  simp only [Function.Periodic.qParam, Complex.ofReal_one, div_one, tauHalf, UpperHalfPlane.coe_mk]
  have hexp : 2 * (Real.pi : ℂ) * Complex.I * ((1 + Complex.I) / 2) =
      (Real.pi : ℂ) * Complex.I + ((-Real.pi : ℝ) : ℂ) := by
    push_cast; linear_combination (Real.pi : ℂ) * Complex.I_mul_I
  rw [hexp, Complex.exp_add, Complex.exp_pi_mul_I, Complex.ofReal_exp]; ring

/-- Classical evaluation $P(e^{-2\pi}) = 3 / \pi$. -/
theorem ramanujanP_exp_neg_two_pi :
    ramanujanP (Real.exp (-2 * Real.pi) : ℂ) = 3 / (Real.pi : ℂ) := by
  rw [← qParam_one_I, ramanujanP_qParam]
  have hS_act : ModularGroup.S • UpperHalfPlane.I = UpperHalfPlane.I := by
    apply UpperHalfPlane.ext; rw [UpperHalfPlane.specialLinearGroup_apply]; simp [ModularGroup.S]
  have hdenom : UpperHalfPlane.denom ModularGroup.S UpperHalfPlane.I = Complex.I :=
    ModularGroup.denom_S UpperHalfPlane.I
  have hS_slash : (EisensteinSeries.E2 ∣[(2 : ℤ)] ModularGroup.S) UpperHalfPlane.I =
      -EisensteinSeries.E2 UpperHalfPlane.I := by
    rw [ModularForm.SL_slash_apply, hS_act, hdenom, zpow_neg, zpow_two, Complex.I_mul_I]; ring
  have hS_eq := congrFun
    (ModularForm.E2_slash_eq_add_twelve_smul_slAutomorphicDefect ModularGroup.S) UpperHalfPlane.I
  rw [hS_slash, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    ModularForm.slAutomorphicDefect_apply, hdenom] at hS_eq
  have hc : (ModularGroup.S 1 0 : ℂ) = 1 := by simp [ModularGroup.S]
  have hterm : (12 : ℂ) * ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ * (1 / Complex.I)) =
      -6 / (Real.pi : ℂ) := by
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    rw [mul_inv_rev, mul_inv_rev, one_div,
      show (12 : ℂ) * (Complex.I⁻¹ * ((Real.pi : ℂ)⁻¹ * 2⁻¹) * Complex.I⁻¹) =
        6 * (Real.pi : ℂ)⁻¹ * (Complex.I * Complex.I)⁻¹ by ring,
      Complex.I_mul_I, inv_neg, inv_one]; field_simp [hpi]
  rw [hc, hterm] at hS_eq
  linear_combination -(1 / 2 : ℂ) * hS_eq

/-- Classical evaluation $P(-e^{-\pi}) = 6 / \pi$. -/
theorem ramanujanP_neg_exp_neg_pi :
    ramanujanP (-Real.exp (-Real.pi) : ℂ) = 6 / (Real.pi : ℂ) := by
  rw [← qParam_one_tauHalf, ramanujanP_qParam]
  let γ : SL(2, ℤ) := ⟨!![1, -1; 2, -1], by decide⟩
  have hγ_denom : UpperHalfPlane.denom γ tauHalf = Complex.I := by
    rw [ModularGroup.denom_apply]
    simp only [γ, tauHalf, UpperHalfPlane.coe_mk, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Int.cast_ofNat,
      Int.cast_neg, Int.cast_one]
    ring
  have hγ_act : γ • tauHalf = tauHalf := by
    apply UpperHalfPlane.ext
    rw [UpperHalfPlane.specialLinearGroup_apply]
    simp only [γ, tauHalf, UpperHalfPlane.coe_mk, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, map_one, map_neg,
      map_ofNat, Complex.ofReal_one, Complex.ofReal_neg, Complex.ofReal_ofNat]
    have hden : 2 * ((1 + Complex.I) / 2) + -1 = Complex.I := by ring
    rw [hden, div_eq_iff Complex.I_ne_zero]; linear_combination -(1 / 2 : ℂ) * Complex.I_sq
  have hγ_slash : (EisensteinSeries.E2 ∣[(2 : ℤ)] γ) tauHalf = -EisensteinSeries.E2 tauHalf := by
    rw [ModularForm.SL_slash_apply, hγ_act, hγ_denom, zpow_neg, zpow_two, Complex.I_mul_I]; ring
  have hγ_eq := congrFun (ModularForm.E2_slash_eq_add_twelve_smul_slAutomorphicDefect γ) tauHalf
  rw [hγ_slash, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    ModularForm.slAutomorphicDefect_apply, hγ_denom] at hγ_eq
  have hc : (γ 1 0 : ℂ) = 2 := by simp [γ]
  have hterm : (12 : ℂ) * ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ * (2 / Complex.I)) =
      -12 / (Real.pi : ℂ) := by
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    rw [mul_inv_rev, mul_inv_rev, div_eq_mul_inv,
      show (12 : ℂ) * (Complex.I⁻¹ * ((Real.pi : ℂ)⁻¹ * 2⁻¹) * (2 * Complex.I⁻¹)) =
        12 * (Real.pi : ℂ)⁻¹ * (Complex.I * Complex.I)⁻¹ by ring,
      Complex.I_mul_I, inv_neg, inv_one]; field_simp [hpi]
  rw [hc, hterm] at hγ_eq
  linear_combination -(1 / 2 : ℂ) * hγ_eq

/-- Classical evaluation $Q(e^{-2\pi}) = \frac{3\pi^2}{4 \Gamma(3/4)^8}$. -/
theorem ramanujanQ_exp_neg_two_pi :
    ramanujanQ (Real.exp (-2 * Real.pi) : ℂ) =
      3 * (Real.pi : ℂ) ^ 2 / (4 * (Real.Gamma (3 / 4 : ℝ) : ℂ) ^ 8) := by
  have hlam1 : Real.ellipticLambda 1 = 1 / 2 := by
    have hinv := Real.ellipticLambda_inv one_pos; rw [div_one] at hinv; linarith
  have hscale : ellipticScale (1 / 2 : ℂ) = (Real.jacobiTheta₃ 1 ^ 2 : ℂ) := by
    have h := ModularForm.ellipticScale_ofReal_ellipticLambda one_pos
    rw [hlam1] at h; simpa using h
  have htau : ellipticTau one_half_mem_ellipticDomain =
      ⟨Complex.I * ((1 / 2 : ℝ) : ℂ), by simp⟩ := by
    have h := ModularForm.ellipticTau_ofReal_ellipticLambda one_pos
    have hcoe : ellipticTau one_half_mem_ellipticDomain =
        ellipticTau (ofReal_mem_ellipticDomain (Real.ellipticLambda_mem_Ioo one_pos)) := by
      apply UpperHalfPlane.ext; simp [ModularForm.coe_ellipticTau, hlam1]
    rw [hcoe, h]
  have h2tau : TauCeti.scaleGL 2 • ellipticTau one_half_mem_ellipticDomain = UpperHalfPlane.I := by
    apply UpperHalfPlane.ext; rw [TauCeti.coe_scaleGL_smul, htau]; simp; ring
  have hE4 := ModularForm.E₄_two_mul_ellipticTau one_half_mem_ellipticDomain
  rw [h2tau, hscale] at hE4
  rw [← qParam_one_I, ramanujanQ_qParam, hE4]
  have hth8 : (Real.jacobiTheta₃ 1 : ℝ) ^ 8 = Real.pi ^ 2 / Real.Gamma (3 / 4 : ℝ) ^ 8 := by
    rw [Real.jacobiTheta₃_one_eq_Gamma_three_fourths, div_pow, ← Real.rpow_natCast,
      ← Real.rpow_mul Real.pi_pos.le]; norm_num
  have hC : ((Real.jacobiTheta₃ 1 : ℂ) ^ 2) ^ 4 =
      (Real.pi : ℂ) ^ 2 / (Real.Gamma (3 / 4 : ℝ) : ℂ) ^ 8 := by
    rw [← pow_mul, show 2 * 4 = 8 by decide, ← Complex.ofReal_pow, hth8]; push_cast; rfl
  rw [hC]; ring

/-- Classical evaluation $Q(-e^{-\pi}) = -4 Q(e^{-2\pi}) = -\frac{3\pi^2}{\Gamma(3/4)^8}$. -/
theorem ramanujanQ_neg_exp_neg_pi :
    ramanujanQ (-Real.exp (-Real.pi) : ℂ) =
      -4 * ramanujanQ (Real.exp (-2 * Real.pi) : ℂ) ∧
    ramanujanQ (-Real.exp (-Real.pi) : ℂ) =
      -3 * (Real.pi : ℂ) ^ 2 / (Real.Gamma (3 / 4 : ℝ) : ℂ) ^ 8 := by
  have hE0 : hahnE (-Real.exp (-Real.pi) : ℂ) = 0 := by
    rw [hahnE_eq_ramanujanP norm_exp_neg_pi_lt_one, neg_exp_neg_pi_sq,
      ramanujanP_exp_neg_two_pi, ramanujanP_neg_exp_neg_pi]; ring
  have hrel := four_mul_ramanujanQ_sq_add_ramanujanQ norm_exp_neg_pi_lt_one
  rw [neg_exp_neg_pi_sq, hE0] at hrel
  have h1 : ramanujanQ (-Real.exp (-Real.pi) : ℂ) =
      -4 * ramanujanQ (Real.exp (-2 * Real.pi) : ℂ) := by linear_combination hrel
  exact ⟨h1, by rw [h1, ramanujanQ_exp_neg_two_pi]; ring⟩

/-- Classical vanishing $R(e^{-2\pi}) = 0$. -/
theorem ramanujanR_exp_neg_two_pi : ramanujanR (Real.exp (-2 * Real.pi) : ℂ) = 0 := by
  rw [← qParam_one_I, ramanujanR_qParam, ModularForm.E₆_I_eq_zero]

/-- Hahn's Eisenstein evaluations at $q = -e^{-\pi}$: $\mathcal{P}(-e^{-\pi}) = 2/\pi$,
$\mathcal{Q}(-e^{-\pi}) = \pi^2 / \Gamma(3/4)^8$, and
$\mathcal{E}(-e^{-\pi}) = \mathcal{R}(-e^{-\pi}) = 0$. -/
theorem hahnPEQR_neg_exp_neg_pi :
    hahnP (-Real.exp (-Real.pi) : ℂ) = 2 / (Real.pi : ℂ) ∧
      hahnQ (-Real.exp (-Real.pi) : ℂ) =
        (Real.pi : ℂ) ^ 2 / (Real.Gamma (3 / 4 : ℝ) : ℂ) ^ 8 ∧
      hahnE (-Real.exp (-Real.pi) : ℂ) = 0 ∧
      hahnR (-Real.exp (-Real.pi) : ℂ) = 0 := by
  have hq := norm_exp_neg_pi_lt_one
  have hE : hahnE (-Real.exp (-Real.pi) : ℂ) = 0 := by
    rw [hahnE_eq_ramanujanP hq, neg_exp_neg_pi_sq, ramanujanP_exp_neg_two_pi,
      ramanujanP_neg_exp_neg_pi]; ring
  have hP : hahnP (-Real.exp (-Real.pi) : ℂ) = 2 / (Real.pi : ℂ) := by
    rw [hahnP_eq_ramanujanP hq, neg_exp_neg_pi_sq, ramanujanP_exp_neg_two_pi,
      ramanujanP_neg_exp_neg_pi]; ring
  have hQ : hahnQ (-Real.exp (-Real.pi) : ℂ) =
      (Real.pi : ℂ) ^ 2 / (Real.Gamma (3 / 4 : ℝ) : ℂ) ^ 8 := by
    have h := ramanujanQ_sq_arg_eq hq
    rw [neg_exp_neg_pi_sq, hE, ramanujanQ_exp_neg_two_pi] at h
    linear_combination -(4 / 3 : ℂ) * h
  have hR : hahnR (-Real.exp (-Real.pi) : ℂ) = 0 := by
    rw [hahnR_eq_hahnE_mul_hahnQ hq, hE, zero_mul]
  exact ⟨hP, hQ, hE, hR⟩

/-- Classical vanishing $R(-e^{-\pi}) = 0$. -/
theorem ramanujanR_neg_exp_neg_pi : ramanujanR (-Real.exp (-Real.pi) : ℂ) = 0 := by
  rw [ramanujanR_eq_neg_eight_mul_hahnE_cube_add_nine_mul_hahnR norm_exp_neg_pi_lt_one,
    hahnPEQR_neg_exp_neg_pi.2.2.1, hahnPEQR_neg_exp_neg_pi.2.2.2]; ring

/-- Exact evaluations of $\widetilde{\Phi}_{0, 1}, \widetilde{\Phi}_{0, 5},
\widetilde{\Phi}_{1, 6}, \widetilde{\Phi}_{2, 7}$ at $q = -e^{-\pi}$. -/
theorem altRamanujanPhi_cor_t5 :
    altRamanujanPhi 0 1 (-Real.exp (-Real.pi) : ℂ) = 1 / (4 * (Real.pi : ℂ)) - 1 / 8 ∧
      altRamanujanPhi 0 5 (-Real.exp (-Real.pi) : ℂ) = -1 / 8 ∧
      altRamanujanPhi 1 6 (-Real.exp (-Real.pi) : ℂ) =
        -(Real.pi : ℂ) ^ 4 / (16 * (Real.Gamma (3 / 4 : ℝ) : ℂ) ^ 16) ∧
      altRamanujanPhi 2 7 (-Real.exp (-Real.pi) : ℂ) =
        -7 * (Real.pi : ℂ) ^ 3 / (16 * (Real.Gamma (3 / 4 : ℝ) : ℂ) ^ 16) := by
  have hq := norm_exp_neg_pi_lt_one
  obtain ⟨hP, hQ, hE, hR⟩ := hahnPEQR_neg_exp_neg_pi
  refine ⟨by rw [altRamanujanPhi_zero_one hq, hP]; ring,
    by rw [altRamanujanPhi_zero_five hq, hR]; ring, ?_, ?_⟩
  · have h := altRamanujanPhi_one_six hq; rw [hP, hQ, hE, hR] at h
    linear_combination (1 / 16 : ℂ) * h
  · have h := altRamanujanPhi_two_seven hq; rw [hP, hQ, hE, hR] at h
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hG : (Real.Gamma (3 / 4 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.Gamma_pos_of_pos (by norm_num)).ne'
    have hstep : 64 * altRamanujanPhi 2 7 (-Real.exp (-Real.pi) : ℂ) =
        -28 * (Real.pi : ℂ) ^ 3 / (Real.Gamma (3 / 4 : ℝ) : ℂ) ^ 16 := by
      rw [h]; field_simp [hpi, hG]; ring
    linear_combination (1 / 64 : ℂ) * hstep

private lemma eisensteinSeriesDisk_eq_monomial {k a b : ℕ} (hk : 2 ≤ k)
    (huniq : ∀ e : Fin 2 →₀ ℕ, 4 * e 0 + 6 * e 1 = 2 * k →
      e = Finsupp.single 0 a + Finsupp.single 1 b) {q : ℂ} (hq : ‖q‖ < 1) :
    eisensteinSeriesDisk k q = ramanujanQ q ^ a * ramanujanR q ^ b := by
  obtain ⟨G, hGwh, hGeval⟩ := arxiv_2304_13978.exists_mvPolynomial_eisensteinSeriesDisk hk
  set e₀ : Fin 2 →₀ ℕ := Finsupp.single 0 a + Finsupp.single 1 b
  have hX : (MvPolynomial.X (0 : Fin 2) ^ a * MvPolynomial.X (1 : Fin 2) ^ b :
      MvPolynomial (Fin 2) ℚ) = MvPolynomial.monomial e₀ 1 := by
    rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_pow, MvPolynomial.monomial_pow,
      MvPolynomial.monomial_mul_monomial, one_pow, one_pow, mul_one, Finsupp.smul_single,
      Finsupp.smul_single, smul_eq_mul, smul_eq_mul, mul_one, mul_one]
  have hG_mon : G =
      MvPolynomial.C (G.coeff e₀) * (MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b) := by
    ext e
    by_cases he : e = e₀
    · subst he; rw [MvPolynomial.coeff_C_mul, hX, MvPolynomial.coeff_monomial,
        ite_eq_left_iff.mpr fun h ↦ absurd rfl h, mul_one]
    · have hneq : Finsupp.weight (![4, 6] : Fin 2 → ℕ) e ≠ 2 * k := fun hw ↦
        he (huniq e (by simpa [Finsupp.weight_eq_sum, Fin.sum_univ_two, mul_comm] using hw))
      rw [hGwh.coeff_eq_zero e hneq, MvPolynomial.coeff_C_mul, hX, MvPolynomial.coeff_monomial,
        ite_eq_right_iff.mpr fun h ↦ absurd h.symm he, mul_zero]
  have h0 := hGeval 0 (by simp)
  rw [hG_mon, eisensteinSeriesDisk_zero] at h0
  simp only [map_mul, map_pow, MvPolynomial.aeval_C, MvPolynomial.aeval_X, Matrix.cons_val_zero,
    Matrix.cons_val_one, ramanujanQ_zero, ramanujanR_zero, one_pow, mul_one] at h0
  rw [hGeval q hq, hG_mon]
  simp only [map_mul, map_pow, MvPolynomial.aeval_C, MvPolynomial.aeval_X, Matrix.cons_val_zero,
    Matrix.cons_val_one, h0.symm, one_mul]

/-- Weight-$10$ Eisenstein identity $E_{10}(q) = Q(q) R(q)$ on $\lVert q \rVert < 1$. -/
theorem eisensteinSeriesDisk_five_eq_mul {q : ℂ} (hq : ‖q‖ < 1) :
    eisensteinSeriesDisk 5 q = ramanujanQ q * ramanujanR q := by
  simpa using eisensteinSeriesDisk_eq_monomial (k := 5) (a := 1) (b := 1) (by decide)
    (fun e he ↦ by ext i; fin_cases i <;> simp <;> omega) hq

/-- Weight-$14$ Eisenstein identity $E_{14}(q) = Q(q)^2 R(q)$ on $\lVert q \rVert < 1$. -/
theorem eisensteinSeriesDisk_seven_eq_sq_mul {q : ℂ} (hq : ‖q‖ < 1) :
    eisensteinSeriesDisk 7 q = ramanujanQ q ^ 2 * ramanujanR q := by
  simpa using eisensteinSeriesDisk_eq_monomial (k := 7) (a := 2) (b := 1) (by decide)
    (fun e he ↦ by ext i; fin_cases i <;> simp <;> omega) hq

/-- Exact evaluation $\widetilde{\Phi}_{0, 9}(-e^{-\pi}) = -31 / 8$. -/
theorem altRamanujanPhi_zero_nine_neg_exp_neg_pi :
    altRamanujanPhi 0 9 (-Real.exp (-Real.pi) : ℂ) = -31 / 8 := by
  have hq := norm_exp_neg_pi_lt_one
  have hE10_1 : eisensteinSeriesDisk 5 (-Real.exp (-Real.pi) : ℂ) = 0 := by
    rw [eisensteinSeriesDisk_five_eq_mul hq, ramanujanR_neg_exp_neg_pi, mul_zero]
  have hE10_2 : eisensteinSeriesDisk 5 (Real.exp (-2 * Real.pi) : ℂ) = 0 := by
    rw [eisensteinSeriesDisk_five_eq_mul norm_exp_neg_two_pi_lt_one,
      ramanujanR_exp_neg_two_pi, mul_zero]
  have hPhi : ∀ w : ℂ, ramanujanPhi 0 9 w = (1 - eisensteinSeriesDisk 5 w) / 264 := fun w ↦ by
    have hE := eisensteinSeriesDisk_five_eq_tsum w
    rw [ramanujanPhi_def]; simp only [Nat.sub_zero, pow_zero, one_mul]
    linear_combination (1 / 264 : ℂ) * hE
  rw [altRamanujanPhi_eq_ramanujanPhi_sub (by decide) hq, neg_exp_neg_pi_sq, hPhi, hPhi,
    hE10_1, hE10_2]; norm_num

/-- Exact evaluation $\widetilde{\Phi}_{0, 13}(-e^{-\pi}) = -5461 / 8$. -/
theorem altRamanujanPhi_zero_thirteen_neg_exp_neg_pi :
    altRamanujanPhi 0 13 (-Real.exp (-Real.pi) : ℂ) = -5461 / 8 := by
  have hq := norm_exp_neg_pi_lt_one
  have hE14_1 : eisensteinSeriesDisk 7 (-Real.exp (-Real.pi) : ℂ) = 0 := by
    rw [eisensteinSeriesDisk_seven_eq_sq_mul hq, ramanujanR_neg_exp_neg_pi, mul_zero]
  have hE14_2 : eisensteinSeriesDisk 7 (Real.exp (-2 * Real.pi) : ℂ) = 0 := by
    rw [eisensteinSeriesDisk_seven_eq_sq_mul norm_exp_neg_two_pi_lt_one,
      ramanujanR_exp_neg_two_pi, mul_zero]
  have hPhi : ∀ w : ℂ, ramanujanPhi 0 13 w = (1 - eisensteinSeriesDisk 7 w) / 24 := fun w ↦ by
    have hE := eisensteinSeriesDisk_seven_eq_tsum w
    rw [ramanujanPhi_def]; simp only [Nat.sub_zero, pow_zero, one_mul]
    linear_combination (1 / 24 : ℂ) * hE
  rw [altRamanujanPhi_eq_ramanujanPhi_sub (by decide) hq, neg_exp_neg_pi_sq, hPhi, hPhi,
    hE14_1, hE14_2]; norm_num

end Papers.arxiv_2304_13978
end
