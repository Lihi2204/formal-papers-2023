module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Subhajit Ghosh, "On the number of
   components of random polynomial lemniscates", arXiv:2306.10795,
   https://arxiv.org/abs/2306.10795, DOI: https://doi.org/10.1214/24-ejp1147. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_10795.Defs
public import TauCeti.Probability.Distributions.CircularLaw

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import Papers.arxiv_2306_10795.Concentration
import Papers.arxiv_2306_10795.Moments
import Papers.arxiv_2306_10795.Potentials
import TauCeti.Analysis.Analytic.ZeroCount
import TauCeti.Analysis.Complex.Conformal.Rouche

/-!
# Root-to-Critical-Point Pairing on the Upper Annulus

Formalization of Lemma 3.2 from Subhajit Ghosh, *On the Number of components
of random polynomial lemniscates* (`main.tex`, lines 651–717),
proving under standard Lean axioms that for i.i.d. `circularLaw` roots `X`, conditioned on `X 0`
lying in the annulus `D_n = {z : ℂ | 3 / n^{1/4} < ‖z‖ ∧ ‖z‖ ≤ 1 - 1 / √n}`, there exists a
unique critical point of `randomRootPoly X n` in `Metric.ball (X 0) (n^{-3/4})` with conditional
probability at least `1 - C / √n`.

The proof replaces the external Kabluchko references by self-contained arguments under standard Lean
axioms:
1. Deterministic Rouché pairing (`TauCeti.rouche` and
   `AnalyticOnNhd.exists_finset_finsum_analyticOrderNatAt_ball_eq_sum`).
2. Truncated inverse-square layer-cake bound `(I)` on `circularLaw`.
3. Elementary `L^{3/2}` von Bahr–Esseen inequality `(II)` for mean-zero independent variables.
4. Integration over the annulus `D_n` via `measureReal_mem_and_prod_eq_setIntegral` and
   `integral_norm_sub_neg_rpow_circularLaw_le`.

## Main declarations

- `Papers.arxiv_2306_10795.cond_real_existsUnique_criticalPoint_ball`
- `Papers.arxiv_2306_10795.cond_real_existsUnique_criticalPoint_ball_of_one_le`
- `Papers.arxiv_2306_10795.exists_pairing_witness`

## Source correspondence

- `\label{pairing}` (`main.tex`, lines 651–717) —
  `Papers.arxiv_2306_10795.cond_real_existsUnique_criticalPoint_ball`,
  `Papers.arxiv_2306_10795.cond_real_existsUnique_criticalPoint_ball_of_one_le`.
-/

public section

open Complex Filter MeasureTheory Metric Polynomial ProbabilityTheory Real Set
open scoped ComplexConjugate ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2306_10795

noncomputable section

/-! ### 1. Deterministic Rouché critical-point pairing -/

private lemma derivative_finset_prod_X_sub_C {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (y : ι → ℂ) :
    (∏ j ∈ s, (Polynomial.X - Polynomial.C (y j))).derivative =
      ∑ j ∈ s, ∏ k ∈ s.erase j, (Polynomial.X - Polynomial.C (y k)) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Polynomial.derivative_mul, Polynomial.derivative_sub,
      Polynomial.derivative_X, Polynomial.derivative_C, sub_zero, one_mul, ih,
      Finset.sum_insert ha, Finset.erase_insert ha, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hja : j ≠ a := fun h ↦ ha (h ▸ hj)
    rw [Finset.erase_insert_of_ne hja.symm, Finset.prod_insert (by simp [ha])]

private lemma analyticAt_finset_sum {s : Finset ℕ} {f : ℕ → ℂ → ℂ} {z : ℂ}
    (hf : ∀ j ∈ s, AnalyticAt ℂ (f j) z) :
    AnalyticAt ℂ (fun w ↦ ∑ j ∈ s, f j w) z := by
  induction s using Finset.induction_on with
  | empty => simp [analyticAt_const]
  | @insert a s ha ih =>
    have heq : (fun w ↦ ∑ j ∈ insert a s, f j w) =
        fun w ↦ f a w + ∑ j ∈ s, f j w := by
      ext w; exact Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private theorem existsUnique_isRoot_derivative_of_rouche_bounds
    {n : ℕ} (hn : 4 ≤ n) {u : ℂ} {y : ℕ → ℂ}
    (hu_lb : 3 / (n : ℝ) ^ (1 / 4 : ℝ) < ‖u‖)
    (hsep : ∀ j ∈ Finset.Ico 1 n, 3 * (n : ℝ) ^ (-(3 / 4 : ℝ)) < ‖u - y j‖)
    (hI : (3 * (n : ℝ) ^ (-(3 / 4 : ℝ)) / (2 * (n : ℝ))) *
        ∑ j ∈ Finset.Ico 1 n, (‖u - y j‖ ^ 2)⁻¹ < ‖u‖ / 6)
    (hII : ‖(n : ℂ)⁻¹ *
        ∑ j ∈ Finset.Ico 1 n, ((u - y j)⁻¹ - starRingEnd ℂ u)‖ < ‖u‖ / 6) :
    ∃! ξ ∈ Metric.ball u ((n : ℝ) ^ (-(3 / 4 : ℝ))),
      ((Polynomial.X - Polynomial.C u) *
        ∏ j ∈ Finset.Ico 1 n, (Polynomial.X - Polynomial.C (y j))).derivative.IsRoot ξ := by
  let r : ℝ := (n : ℝ) ^ (-(3 / 4 : ℝ))
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_c : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hr_pos : 0 < r := Real.rpow_pos_of_pos hn_pos _
  have hu_pos : 0 < ‖u‖ := lt_trans (by positivity) hu_lb
  have hu_ne : u ≠ 0 := norm_pos_iff.mp hu_pos
  let Q : ℂ[X] := ∏ j ∈ Finset.Ico 1 n, (Polynomial.X - Polynomial.C (y j))
  let P : ℂ[X] := (Polynomial.X - Polynomial.C u) * Q
  let f : ℂ → ℂ := fun z ↦ (z - u) * starRingEnd ℂ u
  let g : ℂ → ℂ := fun z ↦
    (n : ℂ)⁻¹ + ((z - u) / (n : ℂ)) * ∑ j ∈ Finset.Ico 1 n, (z - y j)⁻¹
  have hz_sep : ∀ z ∈ Metric.closedBall u r, ∀ j ∈ Finset.Ico 1 n,
      (2 / 3 : ℝ) * ‖u - y j‖ < ‖z - y j‖ ∧ z - y j ≠ 0 := by
    intro z hz j hj
    have hzu : ‖z - u‖ ≤ r := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
    have huy : 3 * r < ‖u - y j‖ := hsep j hj
    have huy_pos : 0 < ‖u - y j‖ := lt_trans (by positivity) huy
    have htri : ‖u - y j‖ ≤ ‖z - u‖ + ‖z - y j‖ := by
      calc ‖u - y j‖ = ‖(u - z) + (z - y j)‖ := by ring_nf
        _ ≤ ‖u - z‖ + ‖z - y j‖ := norm_add_le _ _
        _ = ‖z - u‖ + ‖z - y j‖ := by rw [norm_sub_rev]
    have hlow : (2 / 3 : ℝ) * ‖u - y j‖ < ‖z - y j‖ := by linarith
    exact ⟨hlow, norm_pos_iff.mp (lt_trans (by positivity) hlow)⟩
  have hf_ana : AnalyticOnNhd ℂ f (Metric.closedBall u r) := fun z _ ↦
    (analyticAt_id.sub analyticAt_const).mul analyticAt_const
  have hg_ana : AnalyticOnNhd ℂ g (Metric.closedBall u r) := fun z hz ↦ by
    have hsum : AnalyticAt ℂ (fun w ↦ ∑ j ∈ Finset.Ico 1 n, (w - y j)⁻¹) z :=
      analyticAt_finset_sum fun j hj ↦
        (analyticAt_id.sub analyticAt_const).inv (hz_sep z hz j hj).2
    exact analyticAt_const.add
      (((analyticAt_id.sub analyticAt_const).div analyticAt_const hn_c).mul hsum)
  have hderiv_eq : ∀ z ∈ Metric.closedBall u r,
      (n : ℂ) * Q.eval z * g z = P.derivative.eval z := by
    intro z hz
    have hQ_eval : Q.eval z = ∏ j ∈ Finset.Ico 1 n, (z - y j) := by
      simp [Q, Polynomial.eval_prod]
    have hQ_deriv : Q.derivative.eval z =
        Q.eval z * ∑ j ∈ Finset.Ico 1 n, (z - y j)⁻¹ := by
      dsimp only [Q]
      rw [derivative_finset_prod_X_sub_C, ← Polynomial.coe_evalRingHom, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Polynomial.coe_evalRingHom, Polynomial.eval_prod, hQ_eval,
        ← Finset.mul_prod_erase (Finset.Ico 1 n) (fun k ↦ z - y k) hj]
      have hne : z - y j ≠ 0 := (hz_sep z hz j hj).2
      calc (∏ x ∈ (Finset.Ico 1 n).erase j, (Polynomial.X - Polynomial.C (y x)).eval z)
          = ∏ x ∈ (Finset.Ico 1 n).erase j, (z - y x) :=
            Finset.prod_congr rfl fun k _ ↦ by simp
        _ = ((z - y j) * (z - y j)⁻¹) * ∏ x ∈ (Finset.Ico 1 n).erase j, (z - y x) := by
            rw [mul_inv_cancel₀ hne, one_mul]
        _ = (z - y j) * (∏ x ∈ (Finset.Ico 1 n).erase j, (z - y x)) * (z - y j)⁻¹ := by ring
    have hP_deriv : P.derivative.eval z = Q.eval z + (z - u) * Q.derivative.eval z := by
      dsimp only [P]
      rw [Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
        Polynomial.derivative_C, sub_zero, one_mul, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    rw [hP_deriv, hQ_deriv]
    dsimp only [g]
    field_simp [hn_c]
  have hQ_ne : ∀ z ∈ Metric.closedBall u r, Q.eval z ≠ 0 := fun z hz ↦ by
    dsimp only [Q]
    rw [Polynomial.eval_prod, Finset.prod_ne_zero_iff]
    intro j hj
    simpa using (hz_sep z hz j hj).2
  have hrouche : ∀ z ∈ Metric.sphere u r, ‖f z - g z‖ < ‖f z‖ := by
    intro z hz
    have hzc : z ∈ Metric.closedBall u r := Metric.sphere_subset_closedBall hz
    have hzu_norm : ‖z - u‖ = r := by simpa [Metric.mem_sphere, dist_eq_norm] using hz
    have hzu_ne : z - u ≠ 0 := norm_pos_iff.mp (hzu_norm ▸ hr_pos)
    have hf_norm : ‖f z‖ = r * ‖u‖ := by
      dsimp only [f]
      rw [norm_mul, hzu_norm, Complex.norm_conj]
    have hdiff_eq : f z - g z = (z - u) *
        ((n : ℂ)⁻¹ * starRingEnd ℂ u - ((n : ℂ) * (z - u))⁻¹ -
          (n : ℂ)⁻¹ * ∑ j ∈ Finset.Ico 1 n, ((z - y j)⁻¹ - (u - y j)⁻¹) -
          (n : ℂ)⁻¹ * ∑ j ∈ Finset.Ico 1 n, ((u - y j)⁻¹ - starRingEnd ℂ u)) := by
      have hcard : (∑ _j ∈ Finset.Ico 1 n, starRingEnd ℂ u) =
          ((n : ℂ) - 1) * starRingEnd ℂ u := by
        rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub (by omega), Nat.cast_one]
      have hsplit : (n : ℂ)⁻¹ * ∑ j ∈ Finset.Ico 1 n, ((u - y j)⁻¹ - starRingEnd ℂ u) =
          (n : ℂ)⁻¹ * (∑ j ∈ Finset.Ico 1 n, (u - y j)⁻¹) -
            (n : ℂ)⁻¹ * (((n : ℂ) - 1) * starRingEnd ℂ u) := by
        rw [Finset.sum_sub_distrib, hcard, mul_sub]
      dsimp only [f, g]
      rw [Finset.sum_sub_distrib, hsplit]
      field_simp [hn_c, hzu_ne]
      ring
    have h1 : ‖(n : ℂ)⁻¹ * starRingEnd ℂ u‖ ≤ ‖u‖ / 4 := by
      rw [norm_mul, norm_inv, Complex.norm_natCast, Complex.norm_conj, inv_mul_eq_div]
      exact div_le_div_of_nonneg_left hu_pos.le (by norm_num) (by exact_mod_cast hn)
    have h2 : ‖((n : ℂ) * (z - u))⁻¹‖ < ‖u‖ / 3 := by
      rw [norm_inv, norm_mul, Complex.norm_natCast, hzu_norm]
      have hnr : (n : ℝ) * r = (n : ℝ) ^ (1 / 4 : ℝ) := by
        dsimp only [r]
        conv_lhs => lhs; rw [← Real.rpow_one (n : ℝ)]
        rw [← Real.rpow_add hn_pos]
        congr 1; norm_num
      rw [hnr]
      calc ((n : ℝ) ^ (1 / 4 : ℝ))⁻¹ = (3 / (n : ℝ) ^ (1 / 4 : ℝ)) / 3 := by ring
        _ < ‖u‖ / 3 := by linarith
    have h3 : ‖(n : ℂ)⁻¹ * ∑ j ∈ Finset.Ico 1 n, ((z - y j)⁻¹ - (u - y j)⁻¹)‖ < ‖u‖ / 6 := by
      have hterm : ∀ j ∈ Finset.Ico 1 n,
          ‖(z - y j)⁻¹ - (u - y j)⁻¹‖ ≤ (3 * r / 2) * (‖u - y j‖ ^ 2)⁻¹ := by
        intro j hj
        have hzy_ne : z - y j ≠ 0 := (hz_sep z hzc j hj).2
        have huy_pos : 0 < ‖u - y j‖ := lt_trans (by positivity) (hsep j hj)
        have huy_ne : u - y j ≠ 0 := norm_pos_iff.mp huy_pos
        have hsub : (z - y j)⁻¹ - (u - y j)⁻¹ = (u - z) / ((z - y j) * (u - y j)) := by
          field_simp [hzy_ne, huy_ne]; ring
        rw [hsub, norm_div, norm_mul, norm_sub_rev, hzu_norm]
        have hden : (2 / 3 : ℝ) * ‖u - y j‖ ^ 2 ≤ ‖z - y j‖ * ‖u - y j‖ := by
          have hlow := (hz_sep z hzc j hj).1
          nlinarith [mul_le_mul_of_nonneg_right hlow.le huy_pos.le]
        have hden_pos : 0 < (2 / 3 : ℝ) * ‖u - y j‖ ^ 2 := by positivity
        calc r / (‖z - y j‖ * ‖u - y j‖)
            ≤ r / ((2 / 3 : ℝ) * ‖u - y j‖ ^ 2) :=
              div_le_div_of_nonneg_left hr_pos.le hden_pos hden
          _ = (3 * r / 2) * (‖u - y j‖ ^ 2)⁻¹ := by ring
      calc ‖(n : ℂ)⁻¹ * ∑ j ∈ Finset.Ico 1 n, ((z - y j)⁻¹ - (u - y j)⁻¹)‖
          = (n : ℝ)⁻¹ * ‖∑ j ∈ Finset.Ico 1 n, ((z - y j)⁻¹ - (u - y j)⁻¹)‖ := by
            rw [norm_mul, norm_inv, Complex.norm_natCast]
        _ ≤ (n : ℝ)⁻¹ * ∑ j ∈ Finset.Ico 1 n, ‖(z - y j)⁻¹ - (u - y j)⁻¹‖ :=
            mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
        _ ≤ (n : ℝ)⁻¹ * ∑ j ∈ Finset.Ico 1 n, (3 * r / 2) * (‖u - y j‖ ^ 2)⁻¹ :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (by positivity)
        _ = (3 * r / (2 * (n : ℝ))) * ∑ j ∈ Finset.Ico 1 n, (‖u - y j‖ ^ 2)⁻¹ := by
            rw [← Finset.mul_sum]; ring
        _ < ‖u‖ / 6 := hI
    have htri_sum : ‖(n : ℂ)⁻¹ * starRingEnd ℂ u - ((n : ℂ) * (z - u))⁻¹ -
          (n : ℂ)⁻¹ * ∑ j ∈ Finset.Ico 1 n, ((z - y j)⁻¹ - (u - y j)⁻¹) -
          (n : ℂ)⁻¹ * ∑ j ∈ Finset.Ico 1 n, ((u - y j)⁻¹ - starRingEnd ℂ u)‖ < ‖u‖ := by
      have h12 : ‖(n : ℂ)⁻¹ * starRingEnd ℂ u - ((n : ℂ) * (z - u))⁻¹‖ ≤
          ‖(n : ℂ)⁻¹ * starRingEnd ℂ u‖ + ‖((n : ℂ) * (z - u))⁻¹‖ := norm_sub_le _ _
      have h123 : ‖(n : ℂ)⁻¹ * starRingEnd ℂ u - ((n : ℂ) * (z - u))⁻¹ -
            (n : ℂ)⁻¹ * ∑ j ∈ Finset.Ico 1 n, ((z - y j)⁻¹ - (u - y j)⁻¹)‖ ≤
          ‖(n : ℂ)⁻¹ * starRingEnd ℂ u - ((n : ℂ) * (z - u))⁻¹‖ +
            ‖(n : ℂ)⁻¹ * ∑ j ∈ Finset.Ico 1 n, ((z - y j)⁻¹ - (u - y j)⁻¹)‖ := norm_sub_le _ _
      have h1234 : ‖(n : ℂ)⁻¹ * starRingEnd ℂ u - ((n : ℂ) * (z - u))⁻¹ -
            (n : ℂ)⁻¹ * ∑ j ∈ Finset.Ico 1 n, ((z - y j)⁻¹ - (u - y j)⁻¹) -
            (n : ℂ)⁻¹ * ∑ j ∈ Finset.Ico 1 n, ((u - y j)⁻¹ - starRingEnd ℂ u)‖ ≤
          ‖(n : ℂ)⁻¹ * starRingEnd ℂ u - ((n : ℂ) * (z - u))⁻¹ -
            (n : ℂ)⁻¹ * ∑ j ∈ Finset.Ico 1 n, ((z - y j)⁻¹ - (u - y j)⁻¹)‖ +
            ‖(n : ℂ)⁻¹ * ∑ j ∈ Finset.Ico 1 n, ((u - y j)⁻¹ - starRingEnd ℂ u)‖ := norm_sub_le _ _
      linarith
    rw [hdiff_eq, norm_mul, hzu_norm, hf_norm]
    exact mul_lt_mul_of_pos_left htri_sum hr_pos
  have hcount_eq : (∑ᶠ z ∈ Metric.ball u r, analyticOrderNatAt f z) =
      ∑ᶠ z ∈ Metric.ball u r, analyticOrderNatAt g z := TauCeti.rouche hf_ana hg_ana hrouche
  have hconj_ne : starRingEnd ℂ u ≠ 0 := star_ne_zero.mpr hu_ne
  have hf_ord_u : analyticOrderAt f u = 1 := by
    refine (hf_ana u (Metric.mem_closedBall_self hr_pos.le)).analyticOrderAt_eq_natCast.2
      ⟨fun _ ↦ starRingEnd ℂ u, analyticAt_const, hconj_ne, .of_forall fun w ↦ by simp [f]⟩
  have hf_sum : (∑ᶠ z ∈ Metric.ball u r, analyticOrderNatAt f z) = 1 := by
    classical
    have hf_if : (∑ᶠ z ∈ Metric.ball u r, analyticOrderNatAt f z) =
        ∑ᶠ z : ℂ, if z ∈ Metric.ball u r then analyticOrderNatAt f z else 0 := by
      refine finsum_congr fun z ↦ ?_
      split_ifs with hz <;> simp [hz]
    have hsingle : ∀ z : ℂ, z ≠ u → (if z ∈ Metric.ball u r then analyticOrderNatAt f z else 0) =
        0 := fun z hz ↦ by
      split_ifs with hzb
      · have hfz : f z ≠ 0 := mul_ne_zero (sub_ne_zero.mpr hz) hconj_ne
        simp [analyticOrderNatAt,
          (hf_ana z (Metric.ball_subset_closedBall hzb)).analyticOrderAt_eq_zero.2 hfz]
      · rfl
    rw [hf_if, finsum_eq_single _ u hsingle, ite_eq_left (Metric.mem_ball_self hr_pos)]
    simp [analyticOrderNatAt, hf_ord_u]
  have hg_sum : (∑ᶠ z ∈ Metric.ball u r, analyticOrderNatAt g z) = 1 := hcount_eq.symm.trans hf_sum
  have hg_ne_sph : ∀ z ∈ Metric.sphere u r, g z ≠ 0 := fun z hz h0 ↦ by
    have hlt := hrouche z hz
    rw [h0, sub_zero] at hlt
    exact lt_irrefl _ hlt
  obtain ⟨a, ha, hga⟩ :=
    TauCeti.exists_mem_closedBall_ne_zero_of_forall_mem_sphere_ne_zero hr_pos.le hg_ne_sph
  obtain ⟨S, hS_iff, hS_sum⟩ := hg_ana.exists_finset_finsum_analyticOrderNatAt_ball_eq_sum ha hga
  rw [hg_sum] at hS_sum
  have hS_pos : ∀ z ∈ S, 1 ≤ analyticOrderNatAt g z := fun z hz ↦ by
    have hzb : z ∈ Metric.ball u r := (hS_iff z).mp hz |>.1
    have hgz : g z = 0 := (hS_iff z).mp hz |>.2
    have ha_ord : analyticOrderAt g a = 0 := (hg_ana a ha).analyticOrderAt_eq_zero.2 hga
    have hne_top : analyticOrderAt g z ≠ ⊤ :=
      hg_ana.analyticOrderAt_ne_top_of_isPreconnected (convex_closedBall u r).isPreconnected
        ha (Metric.ball_subset_closedBall hzb) (by simp [ha_ord])
    have hne_zero : analyticOrderAt g z ≠ 0 := by
      rw [ne_eq, (hg_ana z (Metric.ball_subset_closedBall hzb)).analyticOrderAt_eq_zero]
      exact not_not.mpr hgz
    have hnat_ne : analyticOrderNatAt g z ≠ 0 := by
      simp [analyticOrderNatAt, ENat.toNat_eq_zero, hne_top, hne_zero]
    omega
  have hcard_le : S.card ≤ 1 := by
    calc S.card = ∑ _z ∈ S, 1 := by simp
      _ ≤ ∑ z ∈ S, analyticOrderNatAt g z := Finset.sum_le_sum hS_pos
      _ = 1 := hS_sum.symm
  have hS_ne : S.Nonempty := by
    by_contra h_empty
    rw [Finset.not_nonempty_iff_eq_empty.mp h_empty, Finset.sum_empty] at hS_sum
    omega
  obtain ⟨ξ, hξ⟩ := Finset.card_eq_one.mp (le_antisymm hcard_le (Finset.card_pos.mpr hS_ne))
  have hξ_ball : ξ ∈ Metric.ball u r ∧ g ξ = 0 := (hS_iff ξ).mp (by rw [hξ]; simp)
  refine ⟨ξ, ⟨hξ_ball.1, ((hderiv_eq ξ (Metric.ball_subset_closedBall hξ_ball.1)).symm.trans
    (by simp [hξ_ball.2]))⟩, fun ζ ⟨hζ_ball, hζ_root⟩ ↦ ?_⟩
  have hζ_g : g ζ = 0 := by
    have he := hderiv_eq ζ (Metric.ball_subset_closedBall hζ_ball)
    rw [Polynomial.IsRoot.def.mp hζ_root, mul_eq_zero] at he
    exact he.resolve_left (mul_ne_zero hn_c (hQ_ne ζ (Metric.ball_subset_closedBall hζ_ball)))
  have hζ_mem : ζ ∈ S := (hS_iff ζ).mpr ⟨hζ_ball, hζ_g⟩
  rw [hξ, Finset.mem_singleton] at hζ_mem
  exact hζ_mem

/-! ### 2. Truncated `r⁻²` layer-cake bound `(I)` -/

private lemma integral_ite_norm_sub_sq_inv_circularLaw_le (u : ℂ) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ ≤ 1) :
    Integrable (fun x : ℂ ↦ if δ < ‖u - x‖ then (‖u - x‖ ^ 2)⁻¹ else 0)
        TauCeti.Probability.circularLaw ∧
      ∫ x : ℂ, (if δ < ‖u - x‖ then (‖u - x‖ ^ 2)⁻¹ else 0)
          ∂TauCeti.Probability.circularLaw ≤
        1 + 2 * Real.log (1 / δ) := by
  let f : ℂ → ℝ := fun x ↦ if δ < ‖u - x‖ then (‖u - x‖ ^ 2)⁻¹ else 0
  have hf_meas : Measurable f :=
    Measurable.ite (measurableSet_lt measurable_const
      (continuous_norm.comp (continuous_const.sub continuous_id)).measurable)
      (((continuous_norm.comp (continuous_const.sub continuous_id)).measurable.pow_const 2).inv)
      measurable_const
  have hf_nn : 0 ≤ᵐ[TauCeti.Probability.circularLaw] f :=
    Filter.Eventually.of_forall fun x ↦ by dsimp only [f]; split_ifs <;> positivity
  have h1_le : (1 : ℝ) ≤ 1 / δ ^ 2 := by
    rw [one_le_div (sq_pos_of_pos hδ0)]
    nlinarith
  have hpart1 : ∫⁻ t in Ioc (0 : ℝ) 1, TauCeti.Probability.circularLaw {x : ℂ | t < f x} ≤
      ENNReal.ofReal 1 := by
    calc ∫⁻ t in Ioc (0 : ℝ) 1, TauCeti.Probability.circularLaw {x : ℂ | t < f x}
        ≤ ∫⁻ _ in Ioc (0 : ℝ) 1, (1 : ℝ≥0∞) := by
          gcongr; exact (measure_mono (subset_univ _)).trans (by simp)
      _ = ENNReal.ofReal 1 := by rw [setLIntegral_const, Real.volume_Ioc, sub_zero, one_mul]
  have hpart2 : ∫⁻ t in Ioc (1 : ℝ) (1 / δ ^ 2),
        TauCeti.Probability.circularLaw {x : ℂ | t < f x} ≤
      ENNReal.ofReal (2 * Real.log (1 / δ)) := by
    have hmono : ∀ t ∈ Ioc (1 : ℝ) (1 / δ ^ 2),
        TauCeti.Probability.circularLaw {x : ℂ | t < f x} ≤ ENNReal.ofReal t⁻¹ := by
      intro t ht
      have ht0 : 0 < t := lt_trans zero_lt_one ht.1
      have hsub : {x : ℂ | t < f x} ⊆ Metric.ball u (Real.sqrt t⁻¹) := by
        intro x hx
        have hfx_pos : 0 < f x := lt_trans ht0 hx
        have hδx : δ < ‖u - x‖ := by
          by_contra! hle
          simp [f, not_lt.mpr hle] at hfx_pos
        have hinv : t < (‖u - x‖ ^ 2)⁻¹ := by simpa [f, hδx] using hx
        have hsq : ‖u - x‖ ^ 2 < t⁻¹ := (lt_inv_comm₀ ht0 (sq_pos_of_pos (lt_trans hδ0 hδx))).1 hinv
        have hsqrt : ‖x - u‖ < Real.sqrt t⁻¹ := by
          rw [norm_sub_rev, ← Real.sqrt_sq (norm_nonneg _)]
          exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq
        simpa [Metric.mem_ball, dist_eq_norm] using hsqrt
      calc TauCeti.Probability.circularLaw {x : ℂ | t < f x}
          ≤ TauCeti.Probability.circularLaw (Metric.ball u (Real.sqrt t⁻¹)) := measure_mono hsub
        _ = ENNReal.ofReal (TauCeti.Probability.circularLaw.real
              (Metric.ball u (Real.sqrt t⁻¹))) := by
            rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
        _ ≤ ENNReal.ofReal ((Real.sqrt t⁻¹) ^ 2) :=
            ENNReal.ofReal_le_ofReal (circularLaw_real_ball_le u (Real.sqrt_nonneg _))
        _ = ENNReal.ofReal t⁻¹ := by rw [Real.sq_sqrt (inv_nonneg.mpr ht0.le)]
    have hint_inv : IntegrableOn (fun t : ℝ ↦ t⁻¹) (Ioc 1 (1 / δ ^ 2)) volume := by
      rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le h1_le]
      refine ContinuousOn.intervalIntegrable (ContinuousOn.inv₀ continuousOn_id fun t ht ↦ ?_)
      rw [Set.uIcc_of_le h1_le] at ht
      linarith [ht.1]
    have hnn_inv : 0 ≤ᵐ[volume.restrict (Ioc 1 (1 / δ ^ 2))] fun t : ℝ ↦ t⁻¹ := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact inv_nonneg.mpr (lt_trans zero_lt_one ht.1).le
    have hlog_eq : ∫ t in (1 : ℝ)..(1 / δ ^ 2), t⁻¹ = 2 * Real.log (1 / δ) := by
      rw [integral_inv_of_pos zero_lt_one (by positivity), div_one,
        show 1 / δ ^ 2 = (1 / δ) ^ 2 by ring, Real.log_pow]
      simp
    calc ∫⁻ t in Ioc (1 : ℝ) (1 / δ ^ 2),
            TauCeti.Probability.circularLaw {x : ℂ | t < f x}
        ≤ ∫⁻ t in Ioc (1 : ℝ) (1 / δ ^ 2), ENNReal.ofReal t⁻¹ :=
          setLIntegral_mono' measurableSet_Ioc hmono
      _ = ENNReal.ofReal (∫ t in (1 : ℝ)..(1 / δ ^ 2), t⁻¹) := by
          rw [← ofReal_integral_eq_lintegral_ofReal hint_inv hnn_inv,
            ← intervalIntegral.integral_of_le h1_le]
      _ = ENNReal.ofReal (2 * Real.log (1 / δ)) := by rw [hlog_eq]
  have hpart3 : ∫⁻ t in Ioi (1 / δ ^ 2),
        TauCeti.Probability.circularLaw {x : ℂ | t < f x} = 0 := by
    refine setLIntegral_eq_zero measurableSet_Ioi fun t ht ↦ ?_
    have hempty : {x : ℂ | t < f x} = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro x hx
      have hfx_le : f x ≤ 1 / δ ^ 2 := by
        dsimp only [f]
        split_ifs with hδx
        · rw [one_div]; exact inv_anti₀ (sq_pos_of_pos hδ0) (pow_le_pow_left₀ hδ0.le hδx.le 2)
        · positivity
      linarith [show 1 / δ ^ 2 < t from ht, show t < f x from hx]
    rw [hempty, measure_empty]; rfl
  have hlog_nn : 0 ≤ 2 * Real.log (1 / δ) :=
    mul_nonneg (by norm_num) (Real.log_nonneg ((one_le_div hδ0).mpr hδ1))
  have htotal : ∫⁻ x : ℂ, ENNReal.ofReal (f x) ∂TauCeti.Probability.circularLaw ≤
      ENNReal.ofReal (1 + 2 * Real.log (1 / δ)) := by
    rw [lintegral_eq_lintegral_meas_lt TauCeti.Probability.circularLaw hf_nn hf_meas.aemeasurable,
      (Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1)).symm,
      lintegral_union measurableSet_Ioi Ioc_disjoint_Ioi_same,
      (Ioc_union_Ioi_eq_Ioi h1_le).symm,
      lintegral_union measurableSet_Ioi Ioc_disjoint_Ioi_same, hpart3, add_zero]
    exact (add_le_add hpart1 hpart2).trans_eq (ENNReal.ofReal_add zero_le_one hlog_nn).symm
  have hint : Integrable f TauCeti.Probability.circularLaw :=
    (lintegral_ofReal_ne_top_iff_integrable hf_meas.aestronglyMeasurable hf_nn).mp
      (htotal.trans_lt ENNReal.ofReal_lt_top).ne
  refine ⟨hint, (ENNReal.ofReal_le_ofReal_iff (by linarith)).mp ?_⟩
  rw [ofReal_integral_eq_lintegral_ofReal hint hf_nn]
  exact htotal

private lemma prob_badI_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℂ} (hident : ∀ j : ℕ, IdentDistrib (X j) (X 0) P P)
    (hmap0 : P.map (X 0) = TauCeti.Probability.circularLaw) {n : ℕ} (hn : 16 ≤ n) {u : ℂ}
    (hu : u ≠ 0) :
    let r : ℝ := (n : ℝ) ^ (-(3 / 4 : ℝ))
    P.real {ω | (∀ j ∈ Finset.Ico 1 n, 3 * r < ‖u - X j ω‖) ∧
        ‖u‖ / 6 ≤ (3 * r / (2 * (n : ℝ))) * ∑ j ∈ Finset.Ico 1 n, (‖u - X j ω‖ ^ 2)⁻¹} ≤
      81 / (‖u‖ * √(n : ℝ)) := by
  intro r
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hsqrt_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hr_pos : 0 < r := Real.rpow_pos_of_pos hn_pos _
  have hδ1 : 3 * r ≤ 1 := by
    have hn16 : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have h8_le : (8 : ℝ) ≤ (n : ℝ) ^ (3 / 4 : ℝ) := by
      have h16_pow : (16 : ℝ) ^ (3 / 4 : ℝ) = 8 := by
        rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, ← Real.rpow_natCast,
          ← Real.rpow_mul (by norm_num)]
        norm_num
      exact h16_pow ▸ Real.rpow_le_rpow (by norm_num) hn16 (by norm_num)
    have hr_inv : r = ((n : ℝ) ^ (3 / 4 : ℝ))⁻¹ := Real.rpow_neg hn_pos.le _
    rw [hr_inv, ← div_eq_mul_inv, div_le_one (by positivity)]
    linarith
  let f : ℂ → ℝ := fun x ↦ if 3 * r < ‖u - x‖ then (‖u - x‖ ^ 2)⁻¹ else 0
  have hf_meas : Measurable f :=
    Measurable.ite (measurableSet_lt measurable_const
      (continuous_norm.comp (continuous_const.sub continuous_id)).measurable)
      (((continuous_norm.comp (continuous_const.sub continuous_id)).measurable.pow_const 2).inv)
      measurable_const
  obtain ⟨hf_int_c, hf_le_c⟩ :=
    integral_ite_norm_sub_sq_inv_circularLaw_le u (by positivity : 0 < 3 * r) hδ1
  have hX_aem : ∀ j : ℕ, AEMeasurable (X j) P := fun j ↦ (hident j).aemeasurable_fst
  have hf_int : ∀ j : ℕ, Integrable (fun ω ↦ f (X j ω)) P := fun j ↦ by
    refine (integrable_map_measure hf_meas.aestronglyMeasurable (hX_aem j)).mp ?_
    rwa [(hident j).map_eq, hmap0]
  have hf_val : ∀ j : ℕ, ∫ ω, f (X j ω) ∂P = ∫ x : ℂ, f x ∂TauCeti.Probability.circularLaw :=
    fun j ↦ by
      have hm := integral_map (hX_aem j)
        (by rw [(hident j).map_eq, hmap0]; exact hf_int_c.aestronglyMeasurable)
      rw [(hident j).map_eq, hmap0] at hm
      exact hm.symm
  let S : Ω → ℝ := fun ω ↦ (3 * r / (2 * (n : ℝ))) * ∑ j ∈ Finset.Ico 1 n, f (X j ω)
  have hS_int : Integrable S P :=
    (integrable_finsetSum _ fun j _ ↦ hf_int j).const_mul _
  have hS_nn : 0 ≤ᵐ[P] S := Filter.Eventually.of_forall fun ω ↦ mul_nonneg (by positivity)
    (Finset.sum_nonneg fun j _ ↦ by dsimp only [f]; split_ifs <;> positivity)
  have hsub : {ω | (∀ j ∈ Finset.Ico 1 n, 3 * r < ‖u - X j ω‖) ∧
        ‖u‖ / 6 ≤ (3 * r / (2 * (n : ℝ))) * ∑ j ∈ Finset.Ico 1 n, (‖u - X j ω‖ ^ 2)⁻¹} ⊆
      {ω | ‖u‖ / 6 ≤ S ω} := by
    intro ω ⟨hsep, hle⟩
    have hsum_eq : ∑ j ∈ Finset.Ico 1 n, (‖u - X j ω‖ ^ 2)⁻¹ =
        ∑ j ∈ Finset.Ico 1 n, f (X j ω) :=
      Finset.sum_congr rfl fun j hj ↦ by simp [f, hsep j hj]
    change ‖u‖ / 6 ≤ S ω
    dsimp only [S]; rwa [← hsum_eq]
  have hmarkov := mul_meas_ge_le_integral_of_nonneg hS_nn hS_int (‖u‖ / 6)
  have hS_int_val : ∫ ω, S ω ∂P ≤ (27 / 2 : ℝ) / √(n : ℝ) := by
    have heq : ∫ ω, S ω ∂P =
        (3 * r / (2 * (n : ℝ))) * ((n : ℝ) - 1) *
          ∫ x : ℂ, f x ∂TauCeti.Probability.circularLaw := by
      dsimp only [S]
      rw [integral_const_mul, integral_finsetSum _ fun j _ ↦ hf_int j]
      simp_rw [hf_val]
      rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub (by omega), Nat.cast_one]
      ring
    have hlog_le : 1 + 2 * Real.log (1 / (3 * r)) ≤ 9 * (n : ℝ) ^ (1 / 4 : ℝ) := by
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by linarith [show (16 : ℝ) ≤ n by exact_mod_cast hn]
      have h1_le_pow : 1 ≤ (n : ℝ) ^ (1 / 4 : ℝ) := Real.one_le_rpow hn1 (by norm_num)
      have h_inv_le : 1 / (3 * r) ≤ (n : ℝ) := by
        have hr_inv : r⁻¹ = (n : ℝ) ^ (3 / 4 : ℝ) := by
          dsimp only [r]; rw [Real.rpow_neg hn_pos.le, inv_inv]
        have h34_le : (n : ℝ) ^ (3 / 4 : ℝ) ≤ (n : ℝ) := by
          simpa using Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num : (3 / 4 : ℝ) ≤ 1)
        calc 1 / (3 * r) = r⁻¹ / 3 := by ring
          _ ≤ r⁻¹ := by linarith [inv_pos.mpr hr_pos]
          _ = (n : ℝ) ^ (3 / 4 : ℝ) := hr_inv
          _ ≤ (n : ℝ) := h34_le
      have hlog_quarter : Real.log ((n : ℝ) ^ (1 / 4 : ℝ)) ≤ (n : ℝ) ^ (1 / 4 : ℝ) :=
        (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hn_pos _)).trans (by linarith)
      have hlog_n : Real.log (n : ℝ) ≤ 4 * (n : ℝ) ^ (1 / 4 : ℝ) := by
        rw [Real.log_rpow hn_pos] at hlog_quarter; linarith
      have hlog_r : Real.log (1 / (3 * r)) ≤ 4 * (n : ℝ) ^ (1 / 4 : ℝ) :=
        (Real.log_le_log (by positivity) h_inv_le).trans hlog_n
      linarith
    have hcoeff : (3 * r / (2 * (n : ℝ))) * ((n : ℝ) - 1) ≤ 3 * r / 2 := by
      have hfrac : ((n : ℝ) - 1) / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr (by linarith)
      calc (3 * r / (2 * (n : ℝ))) * ((n : ℝ) - 1)
          = (3 * r / 2) * (((n : ℝ) - 1) / (n : ℝ)) := by ring
        _ ≤ (3 * r / 2) * 1 := mul_le_mul_of_nonneg_left hfrac (by positivity)
        _ = 3 * r / 2 := mul_one _
    have hint_nn : 0 ≤ ∫ x : ℂ, f x ∂TauCeti.Probability.circularLaw :=
      integral_nonneg fun x ↦ by dsimp only [f]; split_ifs <;> positivity
    have hrpow_prod : r * (n : ℝ) ^ (1 / 4 : ℝ) = (√(n : ℝ))⁻¹ := by
      dsimp only [r]
      rw [← Real.rpow_add hn_pos, Real.sqrt_eq_rpow, ← Real.rpow_neg hn_pos.le]
      congr 1; norm_num
    calc ∫ ω, S ω ∂P = (3 * r / (2 * (n : ℝ))) * ((n : ℝ) - 1) *
            ∫ x : ℂ, f x ∂TauCeti.Probability.circularLaw := heq
      _ ≤ (3 * r / 2) * (9 * (n : ℝ) ^ (1 / 4 : ℝ)) :=
          mul_le_mul hcoeff (hf_le_c.trans hlog_le) hint_nn (by positivity)
      _ = (27 / 2 : ℝ) * (r * (n : ℝ) ^ (1 / 4 : ℝ)) := by ring
      _ = (27 / 2 : ℝ) / √(n : ℝ) := by rw [hrpow_prod, ← div_eq_mul_inv]
  let E : Set Ω := {ω | (∀ j ∈ Finset.Ico 1 n, 3 * r < ‖u - X j ω‖) ∧
    ‖u‖ / 6 ≤ (3 * r / (2 * (n : ℝ))) * ∑ j ∈ Finset.Ico 1 n, (‖u - X j ω‖ ^ 2)⁻¹}
  have hmeas_le : (‖u‖ / 6) * P.real E ≤ (27 / 2 : ℝ) / √(n : ℝ) :=
    (mul_le_mul_of_nonneg_left (measureReal_mono hsub) (by positivity)).trans
      (hmarkov.trans hS_int_val)
  change P.real E ≤ 81 / (‖u‖ * √(n : ℝ))
  rw [le_div_iff₀ (mul_pos hu_pos hsqrt_pos)]
  have h' : P.real E ≤ ((27 / 2 : ℝ) / √(n : ℝ)) / (‖u‖ / 6) :=
    (le_div_iff₀ (by positivity : 0 < ‖u‖ / 6)).mpr (by linarith [hmeas_le])
  calc P.real E * (‖u‖ * √(n : ℝ))
      ≤ (((27 / 2 : ℝ) / √(n : ℝ)) / (‖u‖ / 6)) * (‖u‖ * √(n : ℝ)) :=
        mul_le_mul_of_nonneg_right h' (by positivity)
    _ = 81 := by field_simp [hu_pos.ne', hsqrt_pos.ne']; ring

/-! ### 3. Elementary `L^{3/2}` von Bahr–Esseen inequality `(II)` -/

private def signedSqrt (a : ℝ) : ℝ := if 0 ≤ a then √a else -√(-a)

private lemma abs_signedSqrt (a : ℝ) : |signedSqrt a| = √|a| := by
  dsimp only [signedSqrt]
  split_ifs with ha
  · rw [abs_of_nonneg ha, abs_of_nonneg (Real.sqrt_nonneg _)]
  · rw [abs_of_neg (not_le.mp ha), abs_neg, abs_of_nonneg (Real.sqrt_nonneg _)]

private lemma signedSqrt_neg (a : ℝ) : signedSqrt (-a) = -signedSqrt a := by
  dsimp only [signedSqrt]
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · rw [ite_eq_left (by linarith : 0 ≤ -a), ite_eq_right (not_le.mpr ha), neg_neg]
  · simp
  · rw [ite_eq_right (not_le.mpr (neg_neg_of_pos ha)), ite_eq_left ha.le, neg_neg]

private lemma measurable_signedSqrt : Measurable signedSqrt :=
  Measurable.ite measurableSet_Ici Real.continuous_sqrt.measurable
    (Real.continuous_sqrt.measurable.comp measurable_neg).neg

private lemma rpow_three_halves_eq_mul_sqrt {x : ℝ} (hx : 0 ≤ x) :
    x ^ (3 / 2 : ℝ) = x * √x := by
  rcases hx.eq_or_lt with rfl | hpos
  · simp
  · rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hpos, Real.rpow_one,
      Real.sqrt_eq_rpow]

private lemma abs_add_one_rpow_three_halves_le (a : ℝ) :
    |a + 1| ^ (3 / 2 : ℝ) ≤ |a| ^ (3 / 2 : ℝ) + (3 / 2 : ℝ) * signedSqrt a + 2 := by
  rcases le_or_gt 0 a with ha | ha
  · let s : ℝ := √a
    have hs : 0 ≤ s := Real.sqrt_nonneg a
    have ha_eq : a = s ^ 2 := (Real.sq_sqrt ha).symm
    have hlhs : |a + 1| ^ (3 / 2 : ℝ) = (s ^ 2 + 1) * √(s ^ 2 + 1) := by
      rw [abs_of_nonneg (by linarith), rpow_three_halves_eq_mul_sqrt (by linarith), ha_eq]
    have hsig : signedSqrt a = s := ite_eq_left ha
    have hrhs_pow : |a| ^ (3 / 2 : ℝ) = s ^ 3 := by
      rw [abs_of_nonneg ha, rpow_three_halves_eq_mul_sqrt ha]
      change a * s = s ^ 3
      rw [ha_eq]; ring
    rw [hlhs, hsig, hrhs_pow]
    have hsq_diff : ((s ^ 2 + 1) * √(s ^ 2 + 1)) ^ 2 ≤ (s ^ 3 + (3 / 2 : ℝ) * s + 2) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (show 0 ≤ s ^ 2 + 1 by positivity), ← pow_succ]
      nlinarith [sq_nonneg (s - 1), mul_nonneg hs (sq_nonneg (s - 1)), sq_nonneg s]
    exact le_of_sq_le_sq hsq_diff (by positivity)
  · rcases le_or_gt (-1) a with ha1 | ha1
    · let s : ℝ := √(-a)
      have hs : 0 ≤ s := Real.sqrt_nonneg (-a)
      have ha_eq : -a = s ^ 2 := (Real.sq_sqrt (by linarith)).symm
      have h1s : 0 ≤ 1 - s ^ 2 := by linarith
      have hsqrt_le : √(1 - s ^ 2) ≤ 1 := Real.sqrt_le_one.mpr (by linarith [sq_nonneg s])
      have hlhs : |a + 1| ^ (3 / 2 : ℝ) ≤ 1 - s ^ 2 := by
        rw [abs_of_nonneg (by linarith), rpow_three_halves_eq_mul_sqrt (by linarith),
          show a + 1 = 1 - s ^ 2 by linarith]
        nlinarith [mul_le_of_le_one_right h1s hsqrt_le]
      have hsig : signedSqrt a = -s := ite_eq_right (not_le.mpr ha)
      have hrhs_pow : |a| ^ (3 / 2 : ℝ) = s ^ 3 := by
        rw [abs_of_neg ha, rpow_three_halves_eq_mul_sqrt (by linarith)]
        change (-a) * s = s ^ 3
        rw [ha_eq]; ring
      rw [hsig, hrhs_pow]
      nlinarith [mul_nonneg (by linarith : 0 ≤ s + 2) (sq_nonneg (s - 1 / 2))]
    · let s : ℝ := √(-a)
      have hs : 1 < s := by
        rw [Real.lt_sqrt (by linarith)]; linarith
      have ha_eq : -a = s ^ 2 := (Real.sq_sqrt (by linarith)).symm
      have hlhs : |a + 1| ^ (3 / 2 : ℝ) = (s ^ 2 - 1) * √(s ^ 2 - 1) := by
        rw [abs_of_neg (by linarith), rpow_three_halves_eq_mul_sqrt (by linarith),
          show -(a + 1) = s ^ 2 - 1 by linarith]
      have hsig : signedSqrt a = -s := ite_eq_right (not_le.mpr ha)
      have hrhs_pow : |a| ^ (3 / 2 : ℝ) = s ^ 3 := by
        rw [abs_of_neg ha, rpow_three_halves_eq_mul_sqrt (by linarith)]
        change (-a) * s = s ^ 3
        rw [ha_eq]; ring
      rw [hlhs, hsig, hrhs_pow]
      have hrhs_nn : 0 ≤ s ^ 3 + (3 / 2 : ℝ) * -s + 2 := by
        nlinarith [mul_nonneg (by linarith : 0 ≤ s + 2) (sq_nonneg (s - 1))]
      have hsq_diff : ((s ^ 2 - 1) * √(s ^ 2 - 1)) ^ 2 ≤ (s ^ 3 + (3 / 2 : ℝ) * -s + 2) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (show 0 ≤ s ^ 2 - 1 by nlinarith), ← pow_succ]
        let u : ℝ := s - 1
        have hu : 0 ≤ u := by linarith
        have hs_eq : s = u + 1 := by dsimp only [u]; ring
        rw [hs_eq]
        nlinarith [sq_nonneg u, pow_nonneg hu 3]
      exact le_of_sq_le_sq hsq_diff hrhs_nn

private lemma signedSqrt_div_of_pos {a b : ℝ} (hb : 0 < b) :
    signedSqrt (a / b) = signedSqrt a / √b := by
  dsimp only [signedSqrt]
  rcases le_or_gt 0 a with ha | ha
  · rw [ite_eq_left (div_nonneg ha hb.le), ite_eq_left ha, Real.sqrt_div ha]
  · rw [ite_eq_right (not_le.mpr (div_neg_of_neg_of_pos ha hb)), ite_eq_right (not_le.mpr ha),
      ← neg_div, Real.sqrt_div (by linarith), neg_div]

private lemma abs_add_rpow_three_halves_le_of_pos (a : ℝ) {b : ℝ} (hb : 0 < b) :
    |a + b| ^ (3 / 2 : ℝ) ≤
      |a| ^ (3 / 2 : ℝ) + (3 / 2 : ℝ) * signedSqrt a * b + 2 * |b| ^ (3 / 2 : ℝ) := by
  have h := abs_add_one_rpow_three_halves_le (a / b)
  have hmul := mul_le_mul_of_nonneg_right h (Real.rpow_pos_of_pos hb (3 / 2 : ℝ)).le
  have hrpow_mul : ∀ x : ℝ, |x / b| ^ (3 / 2 : ℝ) * b ^ (3 / 2 : ℝ) = |x| ^ (3 / 2 : ℝ) :=
    fun x ↦ by
      rw [← Real.mul_rpow (abs_nonneg _) hb.le, abs_div, abs_of_pos hb,
        div_mul_cancel₀ _ hb.ne']
  have h1 : |a / b + 1| ^ (3 / 2 : ℝ) * b ^ (3 / 2 : ℝ) = |a + b| ^ (3 / 2 : ℝ) := by
    rw [show a / b + 1 = (a + b) / b by field_simp [hb.ne'], hrpow_mul]
  have h2 : |a / b| ^ (3 / 2 : ℝ) * b ^ (3 / 2 : ℝ) = |a| ^ (3 / 2 : ℝ) := hrpow_mul a
  have h3 : (3 / 2 : ℝ) * signedSqrt (a / b) * b ^ (3 / 2 : ℝ) =
      (3 / 2 : ℝ) * signedSqrt a * b := by
    rw [signedSqrt_div_of_pos hb, rpow_three_halves_eq_mul_sqrt hb.le]
    have hsb : √b ≠ 0 := (Real.sqrt_pos.mpr hb).ne'
    field_simp [hsb]
  rw [add_mul, add_mul, h1, h2, h3] at hmul
  rw [abs_of_pos hb]
  linarith

private lemma abs_add_rpow_three_halves_le (a b : ℝ) :
    |a + b| ^ (3 / 2 : ℝ) ≤
      |a| ^ (3 / 2 : ℝ) + (3 / 2 : ℝ) * signedSqrt a * b + 2 * |b| ^ (3 / 2 : ℝ) := by
  rcases lt_trichotomy b 0 with hb | rfl | hb
  · have h := abs_add_rpow_three_halves_le_of_pos (-a) (neg_pos.mpr hb)
    rw [show -a + -b = -(a + b) by ring, abs_neg, abs_neg, abs_neg, signedSqrt_neg] at h
    linarith
  · simp
  · exact abs_add_rpow_three_halves_le_of_pos a hb

private lemma mul_le_cube_add_three_halves {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    u * v ≤ u ^ 3 + v ^ (3 / 2 : ℝ) := by
  rcases le_or_gt v (u ^ 2) with h | h
  · calc u * v ≤ u * u ^ 2 := mul_le_mul_of_nonneg_left h hu
      _ = u ^ 3 := by ring
      _ ≤ u ^ 3 + v ^ (3 / 2 : ℝ) := le_add_of_nonneg_right (Real.rpow_nonneg hv _)
  · have hus : u ≤ √v := by
      rw [← Real.sqrt_sq hu]
      exact Real.sqrt_le_sqrt h.le
    calc u * v ≤ √v * v := mul_le_mul_of_nonneg_right hus hv
      _ = v ^ (3 / 2 : ℝ) := by rw [rpow_three_halves_eq_mul_sqrt hv, mul_comm]
      _ ≤ u ^ 3 + v ^ (3 / 2 : ℝ) := le_add_of_nonneg_left (pow_nonneg hu 3)

private lemma integral_abs_sum_range_rpow_three_halves_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : ℕ → Ω → ℝ} (hind : iIndepFun Y P)
    (hY_aem : ∀ j : ℕ, AEMeasurable (Y j) P)
    (hY_int : ∀ j : ℕ, Integrable (fun ω ↦ |Y j ω| ^ (3 / 2 : ℝ)) P)
    (hY_mean : ∀ j : ℕ, ∫ ω, Y j ω ∂P = 0) (k : ℕ) :
    Integrable (fun ω ↦ |∑ j ∈ Finset.range k, Y j ω| ^ (3 / 2 : ℝ)) P ∧
      ∫ ω, |∑ j ∈ Finset.range k, Y j ω| ^ (3 / 2 : ℝ) ∂P ≤
        2 * ∑ j ∈ Finset.range k, ∫ ω, |Y j ω| ^ (3 / 2 : ℝ) ∂P := by
  induction k with
  | zero => simp
  | @succ k ih =>
    let S : Ω → ℝ := fun ω ↦ ∑ j ∈ Finset.range k, Y j ω
    have hS_aem : AEMeasurable S P :=
      Finset.aemeasurable_fun_sum (Finset.range k) fun j _ ↦ hY_aem j
    have hSk1_eq : (fun ω ↦ ∑ j ∈ Finset.range (k + 1), Y j ω) = fun ω ↦ S ω + Y k ω := by
      ext ω; simp [S, Finset.sum_range_succ]
    have hSk1_aem : AEMeasurable (fun ω ↦ S ω + Y k ω) P := hS_aem.add (hY_aem k)
    have hSk1_int : Integrable (fun ω ↦ |S ω + Y k ω| ^ (3 / 2 : ℝ)) P := by
      refine (((ih.1.add (hY_int k)).const_mul 4).mono'
        ((continuous_abs.measurable.comp_aemeasurable hSk1_aem).pow_const _).aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω ↦ ?_))
      dsimp only [Pi.add_apply]
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
      let m : ℝ := max |S ω| |Y k ω|
      have hm_nn : 0 ≤ m := le_trans (abs_nonneg _) (le_max_left _ _)
      have hab : |S ω + Y k ω| ≤ 2 * m :=
        (abs_add_le _ _).trans (by linarith [le_max_left |S ω| |Y k ω|, le_max_right |S ω| |Y k ω|])
      have h2p : (2 : ℝ) ^ (3 / 2 : ℝ) ≤ 4 := by
        calc (2 : ℝ) ^ (3 / 2 : ℝ) ≤ (2 : ℝ) ^ (2 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ = 4 := by norm_num
      have hmp : m ^ (3 / 2 : ℝ) ≤ |S ω| ^ (3 / 2 : ℝ) + |Y k ω| ^ (3 / 2 : ℝ) := by
        dsimp only [m]
        rcases le_total |S ω| |Y k ω| with h | h
        · rw [max_eq_right h]; linarith [Real.rpow_nonneg (abs_nonneg (S ω)) (3 / 2 : ℝ)]
        · rw [max_eq_left h]; linarith [Real.rpow_nonneg (abs_nonneg (Y k ω)) (3 / 2 : ℝ)]
      calc |S ω + Y k ω| ^ (3 / 2 : ℝ) ≤ (2 * m) ^ (3 / 2 : ℝ) :=
            Real.rpow_le_rpow (abs_nonneg _) hab (by norm_num)
        _ = (2 : ℝ) ^ (3 / 2 : ℝ) * m ^ (3 / 2 : ℝ) := Real.mul_rpow (by norm_num) hm_nn
        _ ≤ 4 * m ^ (3 / 2 : ℝ) := mul_le_mul_of_nonneg_right h2p (Real.rpow_nonneg hm_nn _)
        _ ≤ 4 * (|S ω| ^ (3 / 2 : ℝ) + |Y k ω| ^ (3 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_left hmp (by norm_num)
    have hψ_aem : AEMeasurable (fun ω ↦ signedSqrt (S ω)) P :=
      measurable_signedSqrt.comp_aemeasurable hS_aem
    have hψ_int : Integrable (fun ω ↦ signedSqrt (S ω)) P := by
      refine (((integrable_const (1 : ℝ)).add ih.1).mono' hψ_aem.aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω ↦ ?_))
      dsimp only [Pi.add_apply]
      rw [Real.norm_eq_abs, abs_signedSqrt]
      have hsq : √|S ω| ^ 3 = |S ω| ^ (3 / 2 : ℝ) := by
        rw [pow_succ, Real.sq_sqrt (abs_nonneg _), rpow_three_halves_eq_mul_sqrt (abs_nonneg _)]
      rcases le_or_gt (√|S ω|) 1 with h1 | h1
      · linarith [Real.rpow_nonneg (abs_nonneg (S ω)) (3 / 2 : ℝ)]
      · have hp : √|S ω| ≤ √|S ω| ^ 3 := by nlinarith [sq_nonneg (√|S ω|)]
        linarith
    have hYk_int : Integrable (Y k) P := by
      refine (((integrable_const (1 : ℝ)).add (hY_int k)).mono'
        (hY_aem k).aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ ?_))
      dsimp only [Pi.add_apply]; rw [Real.norm_eq_abs]
      rcases le_or_gt |Y k ω| 1 with h1 | h1
      · linarith [Real.rpow_nonneg (abs_nonneg (Y k ω)) (3 / 2 : ℝ)]
      · have hp : |Y k ω| ≤ |Y k ω| ^ (3 / 2 : ℝ) := by
          rw [rpow_three_halves_eq_mul_sqrt (abs_nonneg _)]
          have h1s : 1 ≤ √|Y k ω| := Real.one_le_sqrt.mpr h1.le
          nlinarith [abs_nonneg (Y k ω)]
        linarith
    have hcross_int : Integrable (fun ω ↦ (3 / 2 : ℝ) * signedSqrt (S ω) * Y k ω) P := by
      refine (((ih.1.add (hY_int k)).const_mul (3 / 2 : ℝ)).mono'
        ((hψ_aem.const_mul (3 / 2 : ℝ)).mul (hY_aem k)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω ↦ ?_))
      dsimp only [Pi.add_apply]
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2),
        abs_signedSqrt, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      have h := mul_le_cube_add_three_halves (Real.sqrt_nonneg |S ω|) (abs_nonneg (Y k ω))
      rwa [pow_succ, Real.sq_sqrt (abs_nonneg _),
        ← rpow_three_halves_eq_mul_sqrt (abs_nonneg _)] at h
    have hind_cross : (fun ω ↦ signedSqrt (S ω)) ⟂ᵢ[P] Y k := by
      have hdisj : Disjoint (Finset.range k) ({k} : Finset ℕ) := by simp
      have hind_f := hind.indepFun_finset₀ (Finset.range k) {k} hdisj hY_aem
      let k0 : ({k} : Finset ℕ) := ⟨k, Finset.mem_singleton_self k⟩
      have hc := hind_f.comp
        (φ := fun g : Finset.range k → ℝ ↦ signedSqrt (∑ j : Finset.range k, g j))
        (ψ := fun g : ({k} : Finset ℕ) → ℝ ↦ g k0)
        (measurable_signedSqrt.comp
          (Finset.measurable_sum Finset.univ fun j _ ↦ measurable_pi_apply j))
        (by fun_prop : Measurable fun g : ({k} : Finset ℕ) → ℝ ↦ g k0)
      have hlhs : ((fun g : Finset.range k → ℝ ↦ signedSqrt (∑ j, g j)) ∘ fun a i ↦ Y i.1 a) =
          fun ω ↦ signedSqrt (S ω) := by
        ext ω; exact congrArg signedSqrt (Finset.sum_coe_sort (Finset.range k) (fun j ↦ Y j ω))
      rwa [hlhs] at hc
    have hcross_zero : ∫ ω, (3 / 2 : ℝ) * signedSqrt (S ω) * Y k ω ∂P = 0 := by
      simp_rw [mul_assoc]
      rw [integral_const_mul, hind_cross.integral_fun_mul_eq_mul_integral
        hψ_int.aestronglyMeasurable hYk_int.aestronglyMeasurable, hY_mean k, mul_zero, mul_zero]
    have h12 : Integrable
        (fun ω ↦ |S ω| ^ (3 / 2 : ℝ) + (3 / 2 : ℝ) * signedSqrt (S ω) * Y k ω) P :=
      ih.1.add hcross_int
    have hrhs_int : Integrable (fun ω ↦ |S ω| ^ (3 / 2 : ℝ) +
        (3 / 2 : ℝ) * signedSqrt (S ω) * Y k ω + 2 * |Y k ω| ^ (3 / 2 : ℝ)) P :=
      h12.add ((hY_int k).const_mul 2)
    have hmono := integral_mono hSk1_int hrhs_int fun ω ↦ abs_add_rpow_three_halves_le (S ω) (Y k ω)
    rw [integral_add h12 ((hY_int k).const_mul 2), integral_add ih.1 hcross_int, hcross_zero,
      add_zero, integral_const_mul] at hmono
    have hgoal_eq : (fun ω ↦ |∑ j ∈ Finset.range (k + 1), Y j ω| ^ (3 / 2 : ℝ)) =
        fun ω ↦ |S ω + Y k ω| ^ (3 / 2 : ℝ) := by ext ω; simp [S, Finset.sum_range_succ]
    rw [hgoal_eq]
    refine ⟨hSk1_int, hmono.trans ?_⟩
    rw [Finset.sum_range_succ, mul_add]; linarith [ih.2]

private lemma norm_complex_rpow_three_halves_le (z : ℂ) :
    ‖z‖ ^ (3 / 2 : ℝ) ≤ 4 * (|z.re| ^ (3 / 2 : ℝ) + |z.im| ^ (3 / 2 : ℝ)) := by
  have hnorm_le : ‖z‖ ≤ 2 * max |z.re| |z.im| := by
    calc ‖z‖ ≤ |z.re| + |z.im| := Complex.norm_le_abs_re_add_abs_im z
      _ ≤ 2 * max |z.re| |z.im| := by
          linarith [le_max_left |z.re| |z.im|, le_max_right |z.re| |z.im|]
  have hm_nn : 0 ≤ max |z.re| |z.im| := le_trans (abs_nonneg _) (le_max_left _ _)
  have h2p : (2 : ℝ) ^ (3 / 2 : ℝ) ≤ 4 := by
    calc (2 : ℝ) ^ (3 / 2 : ℝ) ≤ (2 : ℝ) ^ (2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 4 := by norm_num
  have hmp : (max |z.re| |z.im|) ^ (3 / 2 : ℝ) ≤
      |z.re| ^ (3 / 2 : ℝ) + |z.im| ^ (3 / 2 : ℝ) := by
    rcases le_total |z.re| |z.im| with h | h
    · rw [max_eq_right h]; linarith [Real.rpow_nonneg (abs_nonneg z.re) (3 / 2 : ℝ)]
    · rw [max_eq_left h]; linarith [Real.rpow_nonneg (abs_nonneg z.im) (3 / 2 : ℝ)]
  calc ‖z‖ ^ (3 / 2 : ℝ) ≤ (2 * max |z.re| |z.im|) ^ (3 / 2 : ℝ) :=
        Real.rpow_le_rpow (norm_nonneg _) hnorm_le (by norm_num)
    _ = (2 : ℝ) ^ (3 / 2 : ℝ) * (max |z.re| |z.im|) ^ (3 / 2 : ℝ) :=
        Real.mul_rpow (by norm_num) hm_nn
    _ ≤ 4 * (max |z.re| |z.im|) ^ (3 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_right h2p (Real.rpow_nonneg hm_nn _)
    _ ≤ 4 * (|z.re| ^ (3 / 2 : ℝ) + |z.im| ^ (3 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_left hmp (by norm_num)

private lemma integral_norm_sum_Ico_rpow_three_halves_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : ℕ → Ω → ℂ} (hind : iIndepFun Z P) (hZ_aem : ∀ j : ℕ, AEMeasurable (Z j) P)
    (hZ_int : ∀ j : ℕ, Integrable (fun ω ↦ ‖Z j ω‖ ^ (3 / 2 : ℝ)) P)
    (hZ_mean : ∀ j : ℕ, ∫ ω, Z j ω ∂P = 0) (n : ℕ) :
    Integrable (fun ω ↦ ‖∑ j ∈ Finset.Ico 1 n, Z j ω‖ ^ (3 / 2 : ℝ)) P ∧
      ∫ ω, ‖∑ j ∈ Finset.Ico 1 n, Z j ω‖ ^ (3 / 2 : ℝ) ∂P ≤
        16 * ∑ j ∈ Finset.Ico 1 n, ∫ ω, ‖Z j ω‖ ^ (3 / 2 : ℝ) ∂P := by
  let Yre : ℕ → Ω → ℝ := fun j ω ↦ (Z (j + 1) ω).re
  let Yim : ℕ → Ω → ℝ := fun j ω ↦ (Z (j + 1) ω).im
  have hind_shift : iIndepFun (fun j ω ↦ Z (j + 1) ω) P := hind.precomp Nat.succ_injective
  have hind_re : iIndepFun Yre P :=
    hind_shift.comp (fun _ (z : ℂ) ↦ z.re) (fun _ ↦ Complex.continuous_re.measurable)
  have hind_im : iIndepFun Yim P :=
    hind_shift.comp (fun _ (z : ℂ) ↦ z.im) (fun _ ↦ Complex.continuous_im.measurable)
  have hre_aem : ∀ j : ℕ, AEMeasurable (Yre j) P := fun j ↦
    Complex.continuous_re.measurable.comp_aemeasurable (hZ_aem (j + 1))
  have him_aem : ∀ j : ℕ, AEMeasurable (Yim j) P := fun j ↦
    Complex.continuous_im.measurable.comp_aemeasurable (hZ_aem (j + 1))
  have hre_int : ∀ j : ℕ, Integrable (fun ω ↦ |Yre j ω| ^ (3 / 2 : ℝ)) P := fun j ↦ by
    refine (hZ_int (j + 1)).mono'
      ((continuous_abs.measurable.comp_aemeasurable (hre_aem j)).pow_const _).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    exact Real.rpow_le_rpow (abs_nonneg _) (Complex.abs_re_le_norm _) (by norm_num)
  have him_int : ∀ j : ℕ, Integrable (fun ω ↦ |Yim j ω| ^ (3 / 2 : ℝ)) P := fun j ↦ by
    refine (hZ_int (j + 1)).mono'
      ((continuous_abs.measurable.comp_aemeasurable (him_aem j)).pow_const _).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    exact Real.rpow_le_rpow (abs_nonneg _) (Complex.abs_im_le_norm _) (by norm_num)
  have hZ_int1 : ∀ j : ℕ, Integrable (Z j) P := fun j ↦ by
    refine (((integrable_const (1 : ℝ)).add (hZ_int j)).mono'
      (hZ_aem j).aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ ?_))
    dsimp only [Pi.add_apply]
    rcases le_or_gt ‖Z j ω‖ 1 with h1 | h1
    · linarith [Real.rpow_nonneg (norm_nonneg (Z j ω)) (3 / 2 : ℝ)]
    · have hp : ‖Z j ω‖ ≤ ‖Z j ω‖ ^ (3 / 2 : ℝ) := by
        rw [rpow_three_halves_eq_mul_sqrt (norm_nonneg _)]
        have h1s : 1 ≤ √‖Z j ω‖ := Real.one_le_sqrt.mpr h1.le
        nlinarith [norm_nonneg (Z j ω)]
      linarith
  have hre_mean : ∀ j : ℕ, ∫ ω, Yre j ω ∂P = 0 := fun j ↦ by
    change ∫ ω, Complex.reCLM (Z (j + 1) ω) ∂P = 0
    rw [Complex.reCLM.integral_comp_comm (hZ_int1 (j + 1)), hZ_mean (j + 1), map_zero]
  have him_mean : ∀ j : ℕ, ∫ ω, Yim j ω ∂P = 0 := fun j ↦ by
    change ∫ ω, Complex.imCLM (Z (j + 1) ω) ∂P = 0
    rw [Complex.imCLM.integral_comp_comm (hZ_int1 (j + 1)), hZ_mean (j + 1), map_zero]
  obtain ⟨hSre_int, hSre_le⟩ :=
    integral_abs_sum_range_rpow_three_halves_le hind_re hre_aem hre_int hre_mean (n - 1)
  obtain ⟨hSim_int, hSim_le⟩ :=
    integral_abs_sum_range_rpow_three_halves_le hind_im him_aem him_int him_mean (n - 1)
  have hsum_shift : ∀ ω, (∑ j ∈ Finset.Ico 1 n, Z j ω) =
      ∑ j ∈ Finset.range (n - 1), Z (j + 1) ω := fun ω ↦ by
    rw [Finset.sum_Ico_eq_sum_range]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [add_comm 1 j]
  have hsum_re : ∀ ω, (∑ j ∈ Finset.Ico 1 n, Z j ω).re =
      ∑ j ∈ Finset.range (n - 1), Yre j ω := fun ω ↦ by
    rw [hsum_shift ω, Complex.re_sum]
  have hsum_im : ∀ ω, (∑ j ∈ Finset.Ico 1 n, Z j ω).im =
      ∑ j ∈ Finset.range (n - 1), Yim j ω := fun ω ↦ by
    rw [hsum_shift ω, Complex.im_sum]
  have hS_aem : AEMeasurable (fun ω ↦ ∑ j ∈ Finset.Ico 1 n, Z j ω) P :=
    Finset.aemeasurable_fun_sum _ fun j _ ↦ hZ_aem j
  have hnorm_int : Integrable (fun ω ↦ ‖∑ j ∈ Finset.Ico 1 n, Z j ω‖ ^ (3 / 2 : ℝ)) P := by
    refine (((hSre_int.add hSim_int).const_mul 4).mono'
      ((continuous_norm.measurable.comp_aemeasurable hS_aem).pow_const _).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ ?_))
    dsimp only [Pi.add_apply]
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), ← hsum_re ω, ← hsum_im ω]
    exact norm_complex_rpow_three_halves_le _
  refine ⟨hnorm_int, ?_⟩
  have hmono : ∫ ω, ‖∑ j ∈ Finset.Ico 1 n, Z j ω‖ ^ (3 / 2 : ℝ) ∂P ≤
      4 * ((∫ ω, |∑ j ∈ Finset.range (n - 1), Yre j ω| ^ (3 / 2 : ℝ) ∂P) +
        ∫ ω, |∑ j ∈ Finset.range (n - 1), Yim j ω| ^ (3 / 2 : ℝ) ∂P) := by
    rw [← integral_add hSre_int hSim_int, ← integral_const_mul]
    refine integral_mono hnorm_int ((hSre_int.add hSim_int).const_mul 4) fun ω ↦ ?_
    rw [← hsum_re ω, ← hsum_im ω]
    exact norm_complex_rpow_three_halves_le _
  have hre_le_Z : ∑ j ∈ Finset.range (n - 1), ∫ ω, |Yre j ω| ^ (3 / 2 : ℝ) ∂P ≤
      ∑ j ∈ Finset.Ico 1 n, ∫ ω, ‖Z j ω‖ ^ (3 / 2 : ℝ) ∂P := by
    rw [Finset.sum_Ico_eq_sum_range]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [add_comm 1 j]
    exact integral_mono (hre_int j) (hZ_int (j + 1)) fun ω ↦
      Real.rpow_le_rpow (abs_nonneg _) (Complex.abs_re_le_norm _) (by norm_num)
  have him_le_Z : ∑ j ∈ Finset.range (n - 1), ∫ ω, |Yim j ω| ^ (3 / 2 : ℝ) ∂P ≤
      ∑ j ∈ Finset.Ico 1 n, ∫ ω, ‖Z j ω‖ ^ (3 / 2 : ℝ) ∂P := by
    rw [Finset.sum_Ico_eq_sum_range]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [add_comm 1 j]
    exact integral_mono (him_int j) (hZ_int (j + 1)) fun ω ↦
      Real.rpow_le_rpow (abs_nonneg _) (Complex.abs_im_le_norm _) (by norm_num)
  linarith

private lemma prob_badII_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℂ} (hind : iIndepFun X P)
    (hident : ∀ j : ℕ, IdentDistrib (X j) (X 0) P P)
    (hmap0 : P.map (X 0) = TauCeti.Probability.circularLaw) {n : ℕ} (hn : 2 ≤ n)
    {u : ℂ} (hu_ball : u ∈ Metric.ball (0 : ℂ) 1) (hu_ne : u ≠ 0) :
    P.real {ω | ‖u‖ / 6 ≤
        ‖(n : ℂ)⁻¹ * ∑ j ∈ Finset.Ico 1 n, ((u - X j ω)⁻¹ - starRingEnd ℂ u)‖} ≤
      13824 / (‖u‖ ^ (3 / 2 : ℝ) * √(n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
  have hsqrt_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hu1 : ‖u‖ < 1 := by simpa using hu_ball
  let Z : ℕ → Ω → ℂ := fun j ω ↦ (u - X j ω)⁻¹ - starRingEnd ℂ u
  let g : ℂ → ℂ := fun x ↦ (u - x)⁻¹ - starRingEnd ℂ u
  have hg_meas : Measurable g := ((measurable_const.sub measurable_id).inv).sub_const _
  have hX_aem : ∀ j : ℕ, AEMeasurable (X j) P := fun j ↦ (hident j).aemeasurable_fst
  have hind_Z : iIndepFun Z P := hind.comp (fun _ x ↦ g x) (fun _ ↦ hg_meas)
  have hZ_aem : ∀ j : ℕ, AEMeasurable (Z j) P := fun j ↦ hg_meas.comp_aemeasurable (hX_aem j)
  have h_inv_int : Integrable (fun x : ℂ ↦ ‖u - x‖ ^ (-(3 / 2 : ℝ)))
      TauCeti.Probability.circularLaw :=
    integrable_norm_sub_neg_rpow_circularLaw (by norm_num) (by norm_num) u
  have h_inv_le : ∫ x : ℂ, ‖u - x‖ ^ (-(3 / 2 : ℝ)) ∂TauCeti.Probability.circularLaw ≤ 5 := by
    have h := integral_norm_sub_neg_rpow_circularLaw_le (by norm_num : (0 : ℝ) ≤ 3 / 2)
      (by norm_num : (3 / 2 : ℝ) < 2) u
    rw [ite_eq_right (by norm_num : (3 / 2 : ℝ) ≠ 0)] at h
    have hpow_le : (2 : ℝ) ^ (((3 / 2 : ℝ) - 2) / (3 / 2 : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num)
    linarith
  have h_g_pt : ∀ x : ℂ, ‖g x‖ ^ (3 / 2 : ℝ) ≤ 4 * (‖u - x‖ ^ (-(3 / 2 : ℝ)) + 1) := by
    intro x
    have hgx_le : ‖g x‖ ≤ 2 * max ‖u - x‖⁻¹ 1 := by
      have htri : ‖g x‖ ≤ ‖u - x‖⁻¹ + 1 := by
        calc ‖(u - x)⁻¹ - starRingEnd ℂ u‖ ≤ ‖(u - x)⁻¹‖ + ‖starRingEnd ℂ u‖ := norm_sub_le _ _
          _ = ‖u - x‖⁻¹ + ‖u‖ := by rw [norm_inv, Complex.norm_conj]
          _ ≤ ‖u - x‖⁻¹ + 1 := by linarith
      exact htri.trans (by linarith [le_max_left ‖u - x‖⁻¹ 1, le_max_right ‖u - x‖⁻¹ 1])
    have hm_nn : 0 ≤ max ‖u - x‖⁻¹ 1 := le_trans zero_le_one (le_max_right _ _)
    have h2p : (2 : ℝ) ^ (3 / 2 : ℝ) ≤ 4 := by
      calc (2 : ℝ) ^ (3 / 2 : ℝ) ≤ (2 : ℝ) ^ (2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 4 := by norm_num
    have hmp : (max ‖u - x‖⁻¹ 1) ^ (3 / 2 : ℝ) ≤ ‖u - x‖ ^ (-(3 / 2 : ℝ)) + 1 := by
      rcases le_total ‖u - x‖⁻¹ 1 with h | h
      · rw [max_eq_right h, Real.one_rpow]
        linarith [Real.rpow_nonneg (norm_nonneg (u - x)) (-(3 / 2 : ℝ))]
      · rw [max_eq_left h, ← Real.rpow_neg_one, ← Real.rpow_mul (norm_nonneg _),
          show (-1 : ℝ) * (3 / 2 : ℝ) = -(3 / 2 : ℝ) by ring]
        linarith
    calc ‖g x‖ ^ (3 / 2 : ℝ) ≤ (2 * max ‖u - x‖⁻¹ 1) ^ (3 / 2 : ℝ) :=
          Real.rpow_le_rpow (norm_nonneg _) hgx_le (by norm_num)
      _ = (2 : ℝ) ^ (3 / 2 : ℝ) * (max ‖u - x‖⁻¹ 1) ^ (3 / 2 : ℝ) :=
          Real.mul_rpow (by norm_num) hm_nn
      _ ≤ 4 * (max ‖u - x‖⁻¹ 1) ^ (3 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_right h2p (Real.rpow_nonneg hm_nn _)
      _ ≤ 4 * (‖u - x‖ ^ (-(3 / 2 : ℝ)) + 1) := mul_le_mul_of_nonneg_left hmp (by norm_num)
  have h_g_int_c :
      Integrable (fun x : ℂ ↦ ‖g x‖ ^ (3 / 2 : ℝ)) TauCeti.Probability.circularLaw := by
    refine (((h_inv_int.add (integrable_const (1 : ℝ))).const_mul 4).mono'
      ((continuous_norm.measurable.comp hg_meas).pow_const _).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ ?_))
    dsimp only [Pi.add_apply]
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    exact h_g_pt x
  have h_g_int_le : ∫ x : ℂ, ‖g x‖ ^ (3 / 2 : ℝ) ∂TauCeti.Probability.circularLaw ≤ 24 := by
    have hmono : ∫ x : ℂ, ‖g x‖ ^ (3 / 2 : ℝ) ∂TauCeti.Probability.circularLaw ≤
        ∫ x : ℂ, 4 * (‖u - x‖ ^ (-(3 / 2 : ℝ)) + 1) ∂TauCeti.Probability.circularLaw :=
      integral_mono h_g_int_c ((h_inv_int.add (integrable_const (1 : ℝ))).const_mul 4) h_g_pt
    rw [integral_const_mul, integral_add h_inv_int (integrable_const (1 : ℝ)), integral_const,
      probReal_univ, smul_eq_mul, one_mul] at hmono
    linarith
  have hZ_int : ∀ j : ℕ, Integrable (fun ω ↦ ‖Z j ω‖ ^ (3 / 2 : ℝ)) P := fun j ↦ by
    have hm : Measurable (fun x : ℂ ↦ ‖g x‖ ^ (3 / 2 : ℝ)) :=
      hg_meas.norm.pow_const (3 / 2 : ℝ)
    refine (integrable_map_measure hm.aestronglyMeasurable (hX_aem j)).mp ?_
    rwa [(hident j).map_eq, hmap0]
  have hZ_le : ∀ j : ℕ, ∫ ω, ‖Z j ω‖ ^ (3 / 2 : ℝ) ∂P ≤ 24 := fun j ↦ by
    have hm := integral_map (hX_aem j)
      (by rw [(hident j).map_eq, hmap0]; exact h_g_int_c.aestronglyMeasurable)
    rw [(hident j).map_eq, hmap0] at hm
    rw [← hm]
    exact h_g_int_le
  have hZ_mean : ∀ j : ℕ, ∫ ω, Z j ω ∂P = 0 := fun j ↦ by
    have h_sub_inv_int := integrable_sub_inv_circularLaw u
    have hg_c_int : Integrable g TauCeti.Probability.circularLaw :=
      h_sub_inv_int.sub (integrable_const _)
    have hm := integral_map (hX_aem j)
      (by rw [(hident j).map_eq, hmap0]; exact hg_c_int.aestronglyMeasurable)
    rw [(hident j).map_eq, hmap0] at hm
    rw [← hm]
    dsimp only [g]
    rw [integral_sub h_sub_inv_int (integrable_const _), integral_sub_inv_circularLaw hu_ball,
      integral_const, probReal_univ, one_smul, sub_self]
  obtain ⟨hS_int, hS_le⟩ :=
    integral_norm_sum_Ico_rpow_three_halves_le hind_Z hZ_aem hZ_int hZ_mean n
  have h_sum_le : ∫ ω, ‖∑ j ∈ Finset.Ico 1 n, Z j ω‖ ^ (3 / 2 : ℝ) ∂P ≤ 384 * (n : ℝ) := by
    refine hS_le.trans ?_
    calc 16 * ∑ j ∈ Finset.Ico 1 n, ∫ ω, ‖Z j ω‖ ^ (3 / 2 : ℝ) ∂P
        ≤ 16 * ∑ _j ∈ Finset.Ico 1 n, (24 : ℝ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ hZ_le j) (by norm_num)
      _ = 384 * ((n : ℝ) - 1) := by
          rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub (by omega), Nat.cast_one]
          ring
      _ ≤ 384 * (n : ℝ) := by linarith
  let F : Ω → ℝ := fun ω ↦ ‖(n : ℂ)⁻¹ * ∑ j ∈ Finset.Ico 1 n, Z j ω‖ ^ (3 / 2 : ℝ)
  have hF_eq :
      F = fun ω ↦ (n : ℝ) ^ (-(3 / 2 : ℝ)) * ‖∑ j ∈ Finset.Ico 1 n, Z j ω‖ ^ (3 / 2 : ℝ) := by
    ext ω; dsimp only [F]
    rw [norm_mul, norm_inv, Complex.norm_natCast, Real.mul_rpow (by positivity) (norm_nonneg _),
      Real.inv_rpow hn_pos.le, Real.rpow_neg hn_pos.le]
  have hF_int : Integrable F P := by rw [hF_eq]; exact hS_int.const_mul _
  have hF_nn : 0 ≤ᵐ[P] F :=
    Filter.Eventually.of_forall fun ω ↦ Real.rpow_nonneg (norm_nonneg _) _
  have hsub : {ω | ‖u‖ / 6 ≤ ‖(n : ℂ)⁻¹ * ∑ j ∈ Finset.Ico 1 n, Z j ω‖} ⊆
      {ω | (‖u‖ / 6) ^ (3 / 2 : ℝ) ≤ F ω} := fun _ hω ↦
    Real.rpow_le_rpow (by positivity) hω (by norm_num)
  have hmarkov := mul_meas_ge_le_integral_of_nonneg hF_nn hF_int ((‖u‖ / 6) ^ (3 / 2 : ℝ))
  have hF_int_le : ∫ ω, F ω ∂P ≤ 384 / √(n : ℝ) := by
    rw [hF_eq, integral_const_mul]
    calc (n : ℝ) ^ (-(3 / 2 : ℝ)) * ∫ ω, ‖∑ j ∈ Finset.Ico 1 n, Z j ω‖ ^ (3 / 2 : ℝ) ∂P
        ≤ (n : ℝ) ^ (-(3 / 2 : ℝ)) * (384 * (n : ℝ)) :=
          mul_le_mul_of_nonneg_left h_sum_le (Real.rpow_nonneg hn_pos.le _)
      _ = 384 * ((n : ℝ) ^ (-(3 / 2 : ℝ)) * (n : ℝ)) := by ring
      _ = 384 / √(n : ℝ) := by
          conv_lhs => rhs; rhs; rw [← Real.rpow_one (n : ℝ)]
          rw [← Real.rpow_add hn_pos, show -(3 / 2 : ℝ) + 1 = -(1 / 2 : ℝ) by norm_num,
            Real.rpow_neg hn_pos.le, ← Real.sqrt_eq_rpow, ← div_eq_mul_inv]
  have hmeas_mul : (‖u‖ / 6) ^ (3 / 2 : ℝ) * P.real {ω | ‖u‖ / 6 ≤
        ‖(n : ℂ)⁻¹ * ∑ j ∈ Finset.Ico 1 n, Z j ω‖} ≤ 384 / √(n : ℝ) :=
    (mul_le_mul_of_nonneg_left (measureReal_mono hsub)
      (Real.rpow_nonneg (by positivity) _)).trans (hmarkov.trans hF_int_le)
  have h6_le : (6 : ℝ) ^ (3 / 2 : ℝ) ≤ 36 :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num : (3 / 2 : ℝ) ≤ 2)).trans_eq
      (by norm_num)
  have hu6_pos : 0 < (‖u‖ / 6) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos (by positivity) _
  have hdiv : P.real {ω | ‖u‖ / 6 ≤ ‖(n : ℂ)⁻¹ * ∑ j ∈ Finset.Ico 1 n, Z j ω‖} ≤
      (384 / √(n : ℝ)) / (‖u‖ / 6) ^ (3 / 2 : ℝ) := by
    rwa [le_div_iff₀ hu6_pos, mul_comm]
  have hu6_inv : ((‖u‖ / 6) ^ (3 / 2 : ℝ))⁻¹ = (6 : ℝ) ^ (3 / 2 : ℝ) / ‖u‖ ^ (3 / 2 : ℝ) := by
    rw [Real.div_rpow hu_pos.le (by norm_num), inv_div]
  calc P.real {ω | ‖u‖ / 6 ≤ ‖(n : ℂ)⁻¹ * ∑ j ∈ Finset.Ico 1 n, Z j ω‖}
      ≤ (384 / √(n : ℝ)) / (‖u‖ / 6) ^ (3 / 2 : ℝ) := hdiv
    _ = (384 * (6 : ℝ) ^ (3 / 2 : ℝ)) / (‖u‖ ^ (3 / 2 : ℝ) * √(n : ℝ)) := by
        rw [div_eq_mul_inv, hu6_inv]; ring
    _ ≤ (384 * 36) / (‖u‖ ^ (3 / 2 : ℝ) * √(n : ℝ)) := by gcongr
    _ = 13824 / (‖u‖ ^ (3 / 2 : ℝ) * √(n : ℝ)) := by norm_num

/-! ### 4. Annulus integration and Lemma 3.2 -/

private def upperAnnulus (n : ℕ) : Set ℂ :=
  {z : ℂ | 3 / (n : ℝ) ^ (1 / 4 : ℝ) < ‖z‖ ∧ ‖z‖ ≤ 1 - 1 / √(n : ℝ)}

private lemma measurableSet_upperAnnulus (n : ℕ) : MeasurableSet (upperAnnulus n) :=
  (isOpen_lt continuous_const continuous_norm).measurableSet.inter
    (isClosed_le continuous_norm continuous_const).measurableSet

private lemma upperAnnulus_subset_ball {n : ℕ} (hn : 1 ≤ n) :
    upperAnnulus n ⊆ Metric.ball (0 : ℂ) 1 := fun _ hz ↦ by
  rw [Metric.mem_ball, dist_zero_right]
  have hpos : 0 < 1 / √(n : ℝ) := div_pos one_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega)))
  linarith [hz.2]

private lemma circularLaw_real_closedBall_eq_sq {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    TauCeti.Probability.circularLaw.real (Metric.closedBall (0 : ℂ) r) = r ^ 2 := by
  have hsub : Metric.closedBall (0 : ℂ) r ⊆ Metric.ball (0 : ℂ) 1 :=
    Metric.closedBall_subset_ball hr1
  rw [TauCeti.Probability.circularLaw_eq_smul_restrict, measureReal_def, smul_apply, smul_eq_mul,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
    Measure.restrict_apply Metric.isClosed_closedBall.measurableSet, Set.inter_eq_left.mpr hsub,
    Complex.volume_closedBall, ← ENNReal.ofReal_coe_nnreal, NNReal.coe_real_pi,
    ← ENNReal.ofReal_pow hr0, ← ENNReal.ofReal_mul (sq_nonneg r),
    ENNReal.toReal_ofReal (by positivity)]
  field_simp [Real.pi_pos.ne']

private lemma circularLaw_real_upperAnnulus_ge_half {n : ℕ} (hn : 625 ≤ n) :
    (1 / 2 : ℝ) ≤ TauCeti.Probability.circularLaw.real (upperAnnulus n) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqrt25 : (25 : ℝ) ≤ √(n : ℝ) := by
    rw [Real.le_sqrt (by norm_num) hn_pos.le]
    exact_mod_cast hn
  have hquarter5 : (5 : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) := by
    have h625 : (625 : ℝ) ^ (1 / 4 : ℝ) = 5 := by
      rw [show (625 : ℝ) = (5 : ℝ) ^ (4 : ℕ) by norm_num, ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num)]
      norm_num
    exact h625 ▸ Real.rpow_le_rpow (by norm_num) (by exact_mod_cast hn) (by norm_num)
  let r₁ : ℝ := 3 / (n : ℝ) ^ (1 / 4 : ℝ)
  let r₂ : ℝ := 1 - 1 / √(n : ℝ)
  have hr₁_le : r₁ ≤ 3 / 5 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hquarter5
  have hr₂_ge : 24 / 25 ≤ r₂ := by
    have h1 : 1 / √(n : ℝ) ≤ 1 / 25 := div_le_div_of_nonneg_left one_pos.le (by norm_num) hsqrt25
    linarith
  have hr₂_lt1 : r₂ < 1 := by
    have hpos : 0 < 1 / √(n : ℝ) := by positivity
    linarith
  have hdiff_eq : upperAnnulus n =
      Metric.closedBall (0 : ℂ) r₂ \ Metric.closedBall (0 : ℂ) r₁ := by
    ext z
    simp only [upperAnnulus, Set.mem_ofPred_eq, Set.mem_sdiff, Metric.mem_closedBall,
      dist_zero_right, not_le, r₁, r₂]
    exact and_comm
  have hsub_cb : Metric.closedBall (0 : ℂ) r₁ ⊆ Metric.closedBall (0 : ℂ) r₂ :=
    Metric.closedBall_subset_closedBall (by linarith)
  rw [hdiff_eq, measureReal_sdiff hsub_cb Metric.isClosed_closedBall.measurableSet,
    circularLaw_real_closedBall_eq_sq (by linarith) hr₂_lt1]
  have hle1 : TauCeti.Probability.circularLaw.real (Metric.closedBall (0 : ℂ) r₁) ≤ r₁ ^ 2 :=
    circularLaw_real_closedBall_le 0 (by positivity)
  have h24 : (24 / 25 : ℝ) ^ 2 ≤ r₂ ^ 2 := pow_le_pow_left₀ (by norm_num) hr₂_ge 2
  have h35 : r₁ ^ 2 ≤ (3 / 5 : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hr₁_le 2
  linarith

private lemma cond_real_apply_of_nullMeasurable {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {s t : Set Ω} (hs : NullMeasurableSet s P) :
    (P[|s]).real t = P.real (s ∩ t) / P.real s := by
  rw [ProbabilityTheory.cond, measureReal_ennreal_smul_apply, Measure.real,
    Measure.restrict_apply₀' hs, Set.inter_comm t s, ENNReal.toReal_inv, ← Measure.real,
    ← Measure.real, inv_mul_eq_div]

private lemma prob_badSep_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℂ} (hident : ∀ j : ℕ, IdentDistrib (X j) (X 0) P P)
    (hmap0 : P.map (X 0) = TauCeti.Probability.circularLaw) {n : ℕ} (hn : 2 ≤ n) (u : ℂ) :
    P.real {ω | ∃ j ∈ Finset.Ico 1 n, ‖u - X j ω‖ ≤ 3 * (n : ℝ) ^ (-(3 / 4 : ℝ))} ≤
      9 / √(n : ℝ) := by
  let r : ℝ := (n : ℝ) ^ (-(3 / 4 : ℝ))
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hr_pos : 0 < r := Real.rpow_pos_of_pos hn_pos _
  have hunion : {ω | ∃ j ∈ Finset.Ico 1 n, ‖u - X j ω‖ ≤ 3 * r} =
      ⋃ j ∈ Finset.Ico 1 n, {ω | ‖u - X j ω‖ ≤ 3 * r} := by
    ext ω; simp
  rw [hunion]
  have hterm : ∀ j ∈ Finset.Ico 1 n, P.real {ω | ‖u - X j ω‖ ≤ 3 * r} ≤ 9 * r ^ 2 := fun j _ ↦ by
    have hpre : {ω | ‖u - X j ω‖ ≤ 3 * r} = X j ⁻¹' Metric.closedBall u (3 * r) := by
      ext ω; simp [Metric.mem_closedBall, dist_comm, dist_eq_norm]
    rw [hpre, Measure.real,
      ← Measure.map_apply_of_aemeasurable (hident j).aemeasurable_fst
        Metric.isClosed_closedBall.measurableSet,
      (hident j).map_eq, hmap0, ← Measure.real]
    exact (circularLaw_real_closedBall_le u (by positivity)).trans_eq (by ring)
  have hsum_le : P.real (⋃ j ∈ Finset.Ico 1 n, {ω | ‖u - X j ω‖ ≤ 3 * r}) ≤
      ∑ j ∈ Finset.Ico 1 n, P.real {ω | ‖u - X j ω‖ ≤ 3 * r} :=
    measureReal_biUnion_finset_le _ _
  have hpow : (n : ℝ) * r ^ 2 = (√(n : ℝ))⁻¹ := by
    dsimp only [r]
    rw [← Real.rpow_natCast ((n : ℝ) ^ (-(3 / 4 : ℝ))) 2, ← Real.rpow_mul hn_pos.le]
    conv_lhs => lhs; rw [← Real.rpow_one (n : ℝ)]
    rw [← Real.rpow_add hn_pos, Real.sqrt_eq_rpow, ← Real.rpow_neg hn_pos.le]
    congr 1; norm_num
  calc P.real (⋃ j ∈ Finset.Ico 1 n, {ω | ‖u - X j ω‖ ≤ 3 * r})
      ≤ ∑ _j ∈ Finset.Ico 1 n, (9 * r ^ 2) := hsum_le.trans (Finset.sum_le_sum hterm)
    _ = ((n : ℝ) - 1) * (9 * r ^ 2) := by
        rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub (by omega), Nat.cast_one]
    _ ≤ (n : ℝ) * (9 * r ^ 2) := by
        exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = 9 * ((n : ℝ) * r ^ 2) := by ring
    _ = 9 / √(n : ℝ) := by rw [hpow, div_eq_mul_inv]

/-- **Lemma 3.2**: for i.i.d. `circularLaw` roots `X` and `n ≥ N₀`, conditioned
on `X 0` lying in the annulus `{z : ℂ | 3 / n^{1/4} < ‖z‖ ∧ ‖z‖ ≤ 1 - 1 / √n}`, there is a
unique critical point of `randomRootPoly X n` inside `Metric.ball (X 0) (n^{-3/4})` with
conditional probability at least `1 - C / √n`. -/
theorem cond_real_existsUnique_criticalPoint_ball :
    ∃ C > 0, ∃ N₀ : ℕ,
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {X : ℕ → Ω → ℂ}, iIndepFun X P →
        (∀ j : ℕ, IdentDistrib (X j) (X 0) P P) →
        P.map (X 0) = TauCeti.Probability.circularLaw →
        ∀ n ≥ N₀,
          let D_n : Set ℂ :=
            {z : ℂ | 3 / (n : ℝ) ^ (1 / 4 : ℝ) < ‖z‖ ∧ ‖z‖ ≤ 1 - 1 / √(n : ℝ)}
          1 - C / √(n : ℝ) ≤
            (P[|{ω | X 0 ω ∈ D_n}]).real
              {ω | ∃! ξ ∈ Metric.ball (X 0 ω) ((n : ℝ) ^ (-(3 / 4 : ℝ))),
                (randomRootPoly X n ω).derivative.IsRoot ξ} := by
  let C : ℝ := 2 * (9 + 81 * 3 + 13824 * 5)
  refine ⟨C, by norm_num [C], 625, ?_⟩
  intro Ω _ P _ X hind hident hmap0 n hn
  change let D_n := upperAnnulus n; _
  intro D_n
  have hn625 : 625 ≤ n := hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqrt_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hX_aem : ∀ j : ℕ, AEMeasurable (X j) P := fun j ↦ (hident j).aemeasurable_fst
  have hD_meas : MeasurableSet D_n := measurableSet_upperAnnulus n
  have hD_pos : 1 / 2 ≤ P.real {ω | X 0 ω ∈ D_n} := by
    have hpre : {ω | X 0 ω ∈ D_n} = X 0 ⁻¹' D_n := rfl
    rw [hpre, Measure.real, ← Measure.map_apply_of_aemeasurable (hX_aem 0) hD_meas, hmap0,
      ← Measure.real]
    exact circularLaw_real_upperAnnulus_ge_half hn625
  have hD_pos' : 0 < P.real {ω | X 0 ω ∈ D_n} := lt_of_lt_of_le (by norm_num) hD_pos
  let r : ℝ := (n : ℝ) ^ (-(3 / 4 : ℝ))
  let S_prod : Set (ℂ × (Finset.Ico 1 n → ℂ)) :=
    {p | (∀ j : Finset.Ico 1 n, 3 * r < ‖p.1 - p.2 j‖) ∧
      (3 * r / (2 * (n : ℝ))) * ∑ j : Finset.Ico 1 n, (‖p.1 - p.2 j‖ ^ 2)⁻¹ < ‖p.1‖ / 6 ∧
      ‖(n : ℂ)⁻¹ * ∑ j : Finset.Ico 1 n, ((p.1 - p.2 j)⁻¹ - starRingEnd ℂ p.1)‖ < ‖p.1‖ / 6}
  have hS_prod : MeasurableSet S_prod := by
    have h1 : MeasurableSet {p : ℂ × (Finset.Ico 1 n → ℂ) |
        ∀ j : Finset.Ico 1 n, 3 * r < ‖p.1 - p.2 j‖} := by
      rw [show {p : ℂ × (Finset.Ico 1 n → ℂ) | ∀ j : Finset.Ico 1 n, 3 * r < ‖p.1 - p.2 j‖} =
          ⋂ j : Finset.Ico 1 n, {p | 3 * r < ‖p.1 - p.2 j‖} by ext p; simp]
      exact MeasurableSet.iInter fun j ↦ measurableSet_lt measurable_const
        (by fun_prop : Measurable fun p : ℂ × (Finset.Ico 1 n → ℂ) ↦ ‖p.1 - p.2 j‖)
    have h2 : MeasurableSet {p : ℂ × (Finset.Ico 1 n → ℂ) |
        (3 * r / (2 * (n : ℝ))) * ∑ j : Finset.Ico 1 n, (‖p.1 - p.2 j‖ ^ 2)⁻¹ < ‖p.1‖ / 6} := by
      refine measurableSet_lt ?_ ((continuous_norm.comp continuous_fst).div_const 6).measurable
      exact (Measurable.const_mul (Finset.measurable_sum Finset.univ fun j _ ↦
        ((continuous_norm.comp (continuous_fst.sub
          ((continuous_apply j).comp continuous_snd))).pow 2).measurable.inv) _)
    have h3 : MeasurableSet {p : ℂ × (Finset.Ico 1 n → ℂ) |
        ‖(n : ℂ)⁻¹ * ∑ j : Finset.Ico 1 n, ((p.1 - p.2 j)⁻¹ - starRingEnd ℂ p.1)‖ <
          ‖p.1‖ / 6} := by
      refine measurableSet_lt ?_ ((continuous_norm.comp continuous_fst).div_const 6).measurable
      refine continuous_norm.measurable.comp ?_
      refine Measurable.const_mul (Finset.measurable_sum Finset.univ fun j _ ↦ ?_) _
      refine Measurable.sub
        ((by fun_prop : Measurable fun p : ℂ × (Finset.Ico 1 n → ℂ) ↦ p.1 - p.2 j).inv)
        (by fun_prop : Measurable fun p : ℂ × (Finset.Ico 1 n → ℂ) ↦ starRingEnd ℂ p.1)
    exact h1.inter (h2.inter h3)
  have hsub_ev : {ω | X 0 ω ∈ D_n ∧ (X 0 ω, fun j : Finset.Ico 1 n ↦ X j.1 ω) ∈ S_prod} ⊆
      {ω | X 0 ω ∈ D_n} ∩
        {ω | ∃! ξ ∈ Metric.ball (X 0 ω) r, (randomRootPoly X n ω).derivative.IsRoot ξ} := by
    intro ω ⟨h0D, hSω⟩
    refine ⟨h0D, ?_⟩
    obtain ⟨hsep', hI', hII'⟩ := hSω
    have hsep : ∀ j ∈ Finset.Ico 1 n, 3 * r < ‖X 0 ω - X j ω‖ := fun j hj ↦ hsep' ⟨j, hj⟩
    have hI : (3 * r / (2 * (n : ℝ))) * ∑ j ∈ Finset.Ico 1 n, (‖X 0 ω - X j ω‖ ^ 2)⁻¹ <
        ‖X 0 ω‖ / 6 := by
      simpa only [Finset.sum_coe_sort (Finset.Ico 1 n) (fun j ↦ (‖X 0 ω - X j ω‖ ^ 2)⁻¹)] using hI'
    have hII : ‖(n : ℂ)⁻¹ *
        ∑ j ∈ Finset.Ico 1 n, ((X 0 ω - X j ω)⁻¹ - starRingEnd ℂ (X 0 ω))‖ < ‖X 0 ω‖ / 6 := by
      simpa only [Finset.sum_coe_sort (Finset.Ico 1 n)
        (fun j ↦ (X 0 ω - X j ω)⁻¹ - starRingEnd ℂ (X 0 ω))] using hII'
    have hrouche := existsUnique_isRoot_derivative_of_rouche_bounds (by omega : 4 ≤ n)
      h0D.1 hsep hI hII
    have hpoly_eq : randomRootPoly X n ω =
        (Polynomial.X - Polynomial.C (X 0 ω)) *
          ∏ j ∈ Finset.Ico 1 n, (Polynomial.X - Polynomial.C (X j ω)) := by
      rw [randomRootPoly_def]
      exact monicFromRoots_eq_X_sub_mul (by omega) (fun i ↦ X i ω)
    change ∃! ξ ∈ Metric.ball (X 0 ω) r, (randomRootPoly X n ω).derivative.IsRoot ξ
    rwa [hpoly_eq]
  have hfubini := measureReal_mem_and_prod_eq_setIntegral hind (by omega : 1 ≤ n)
    (fun j _ ↦ hX_aem j) hD_meas hS_prod
  rw [hmap0] at hfubini
  let p_good : ℂ → ℝ := fun u ↦ P.real {ω | (u, fun j : Finset.Ico 1 n ↦ X j.1 ω) ∈ S_prod}
  have hp_meas : Measurable p_good := by
    let Y : Ω → (Finset.Ico 1 n → ℂ) := fun ω j ↦ X j.1 ω
    have hY_aem : AEMeasurable Y P := aemeasurable_pi_iff.mpr fun j ↦ hX_aem j.1
    have heq : p_good = fun u ↦ ((P.map Y) {y : Finset.Ico 1 n → ℂ | (u, y) ∈ S_prod}).toReal := by
      ext u
      have hfib : MeasurableSet {y : Finset.Ico 1 n → ℂ | (u, y) ∈ S_prod} :=
        hS_prod.preimage measurable_prodMk_left
      change P.real (Y ⁻¹' {y | (u, y) ∈ S_prod}) = _
      rw [Measure.real, Measure.map_apply_of_aemeasurable hY_aem hfib]
    rw [heq]
    exact (measurable_measure_prodMk_left hS_prod).ennreal_toReal
  have hp_int : IntegrableOn p_good D_n TauCeti.Probability.circularLaw :=
    (Integrable.of_bound hp_meas.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun u ↦ by
      rw [Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_le_one)).integrableOn
  let g_lb : ℂ → ℝ := fun u ↦
    1 - 9 / √(n : ℝ) - (81 / √(n : ℝ)) * ‖(0 : ℂ) - u‖ ^ (-1 : ℝ) -
      (13824 / √(n : ℝ)) * ‖(0 : ℂ) - u‖ ^ (-(3 / 2 : ℝ))
  have h1_int : Integrable (fun _ : ℂ ↦ 1 - 9 / √(n : ℝ)) TauCeti.Probability.circularLaw :=
    integrable_const _
  have hm1_int : Integrable (fun u : ℂ ↦ (81 / √(n : ℝ)) * ‖(0 : ℂ) - u‖ ^ (-1 : ℝ))
      TauCeti.Probability.circularLaw :=
    (integrable_norm_sub_neg_rpow_circularLaw zero_le_one (by norm_num) 0).const_mul _
  have hm32_int : Integrable (fun u : ℂ ↦ (13824 / √(n : ℝ)) * ‖(0 : ℂ) - u‖ ^ (-(3 / 2 : ℝ)))
      TauCeti.Probability.circularLaw :=
    (integrable_norm_sub_neg_rpow_circularLaw (by norm_num) (by norm_num) 0).const_mul _
  have hg_int : Integrable g_lb TauCeti.Probability.circularLaw :=
    (h1_int.sub hm1_int).sub hm32_int
  have hpt_lb : ∀ u ∈ D_n, g_lb u ≤ p_good u := by
    intro u huD
    have hu_ball : u ∈ Metric.ball (0 : ℂ) 1 := upperAnnulus_subset_ball (by omega) huD
    have hu_pos : 0 < ‖u‖ := lt_trans (by positivity) huD.1
    have hu_ne : u ≠ 0 := norm_pos_iff.mp hu_pos
    let B₀ : Set Ω := {ω | ∃ j ∈ Finset.Ico 1 n, ‖u - X j ω‖ ≤ 3 * r}
    let B₁ : Set Ω := {ω | (∀ j ∈ Finset.Ico 1 n, 3 * r < ‖u - X j ω‖) ∧
      ‖u‖ / 6 ≤ (3 * r / (2 * (n : ℝ))) * ∑ j ∈ Finset.Ico 1 n, (‖u - X j ω‖ ^ 2)⁻¹}
    let B₂ : Set Ω := {ω | ‖u‖ / 6 ≤
      ‖(n : ℂ)⁻¹ * ∑ j ∈ Finset.Ico 1 n, ((u - X j ω)⁻¹ - starRingEnd ℂ u)‖}
    have hcov : ({ω | (u, fun j : Finset.Ico 1 n ↦ X j.1 ω) ∈ S_prod} : Set Ω)ᶜ ⊆
        B₀ ∪ B₁ ∪ B₂ := by
      intro ω hω
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, S_prod, not_and, not_lt] at hω
      by_cases h0 : ω ∈ B₀
      · exact Or.inl (Or.inl h0)
      · have hsep : ∀ j ∈ Finset.Ico 1 n, 3 * r < ‖u - X j ω‖ := fun j hj ↦ by
          by_contra! hle
          exact h0 ⟨j, hj, hle⟩
        have h' := hω (fun j ↦ hsep j.1 j.2)
        by_cases h1 : ‖u‖ / 6 ≤
            (3 * r / (2 * (n : ℝ))) * ∑ j ∈ Finset.Ico 1 n, (‖u - X j ω‖ ^ 2)⁻¹
        · exact Or.inl (Or.inr ⟨hsep, h1⟩)
        · refine Or.inr ?_
          change ‖u‖ / 6 ≤
            ‖(n : ℂ)⁻¹ * ∑ j ∈ Finset.Ico 1 n, ((u - X j ω)⁻¹ - starRingEnd ℂ u)‖
          have h1' : (3 * r / (2 * (n : ℝ))) *
              ∑ x : Finset.Ico 1 n, (‖u - X x.1 ω‖ ^ 2)⁻¹ < ‖u‖ / 6 := by
            rw [Finset.sum_coe_sort (Finset.Ico 1 n) (fun j ↦ (‖u - X j ω‖ ^ 2)⁻¹)]
            exact not_le.mp h1
          have h2' := h' h1'
          rwa [Finset.sum_coe_sort (Finset.Ico 1 n)
            (fun j ↦ (u - X j ω)⁻¹ - starRingEnd ℂ u)] at h2'
    have hcompl : 1 - p_good u ≤ P.real B₀ + P.real B₁ + P.real B₂ := by
      have huniv : Set.univ ⊆
          {ω | (u, fun j : Finset.Ico 1 n ↦ X j.1 ω) ∈ S_prod} ∪ (B₀ ∪ B₁ ∪ B₂) := by
        intro ω _
        by_cases hmem : (u, fun j : Finset.Ico 1 n ↦ X j.1 ω) ∈ S_prod
        · exact Or.inl hmem
        · exact Or.inr (hcov hmem)
      have h1 : (1 : ℝ) ≤ p_good u + P.real (B₀ ∪ B₁ ∪ B₂) := by
        calc (1 : ℝ) = P.real (Set.univ : Set Ω) := probReal_univ.symm
          _ ≤ P.real ({ω | (u, fun j : Finset.Ico 1 n ↦ X j.1 ω) ∈ S_prod} ∪
                (B₀ ∪ B₁ ∪ B₂)) := measureReal_mono huniv
          _ ≤ p_good u + P.real (B₀ ∪ B₁ ∪ B₂) := measureReal_union_le _ _
      have h2 : P.real (B₀ ∪ B₁ ∪ B₂) ≤ P.real B₀ + P.real B₁ + P.real B₂ :=
        (measureReal_union_le _ _).trans (add_le_add (measureReal_union_le _ _) le_rfl)
      linarith
    have hb0 : P.real B₀ ≤ 9 / √(n : ℝ) := prob_badSep_le hident hmap0 (by omega) u
    have hb1 : P.real B₁ ≤ 81 / (‖u‖ * √(n : ℝ)) :=
      prob_badI_le hident hmap0 (by omega) hu_ne
    have hb2 : P.real B₂ ≤ 13824 / (‖u‖ ^ (3 / 2 : ℝ) * √(n : ℝ)) :=
      prob_badII_le hind hident hmap0 (by omega) hu_ball hu_ne
    have heq1 : (81 / √(n : ℝ)) * ‖(0 : ℂ) - u‖ ^ (-1 : ℝ) = 81 / (‖u‖ * √(n : ℝ)) := by
      rw [zero_sub, norm_neg, Real.rpow_neg_one]; ring
    have heq2 : (13824 / √(n : ℝ)) * ‖(0 : ℂ) - u‖ ^ (-(3 / 2 : ℝ)) =
        13824 / (‖u‖ ^ (3 / 2 : ℝ) * √(n : ℝ)) := by
      rw [zero_sub, norm_neg, Real.rpow_neg (norm_nonneg _)]; ring
    dsimp only [g_lb]
    rw [heq1, heq2]
    linarith
  have hset_mono : ∫ u in D_n, g_lb u ∂TauCeti.Probability.circularLaw ≤
      ∫ u in D_n, p_good u ∂TauCeti.Probability.circularLaw :=
    setIntegral_mono_on hg_int.integrableOn hp_int hD_meas hpt_lb
  have hm1_val : ∫ u in D_n, (81 / √(n : ℝ)) * ‖(0 : ℂ) - u‖ ^ (-1 : ℝ)
        ∂TauCeti.Probability.circularLaw ≤
      (81 * 3) / √(n : ℝ) := by
    have hfull : ∫ u : ℂ, (81 / √(n : ℝ)) * ‖(0 : ℂ) - u‖ ^ (-1 : ℝ)
          ∂TauCeti.Probability.circularLaw ≤ (81 * 3) / √(n : ℝ) := by
      rw [integral_const_mul]
      have h := integral_norm_sub_neg_rpow_circularLaw_le zero_le_one (by norm_num : (1 : ℝ) < 2) 0
      rw [ite_eq_right one_ne_zero] at h
      have hle3 : (2 : ℝ) + 1 / (2 - 1) * (2 : ℝ) ^ ((1 - 2 : ℝ) / 1) ≤ 3 := by
        rw [show (1 - 2 : ℝ) / 1 = -1 by ring, Real.rpow_neg_one]; norm_num
      calc (81 / √(n : ℝ)) * ∫ u : ℂ, ‖(0 : ℂ) - u‖ ^ (-1 : ℝ) ∂TauCeti.Probability.circularLaw
          ≤ (81 / √(n : ℝ)) * 3 := mul_le_mul_of_nonneg_left (h.trans hle3) (by positivity)
        _ = (81 * 3) / √(n : ℝ) := by ring
    exact (setIntegral_le_integral hm1_int
      (Filter.Eventually.of_forall fun u ↦ by positivity)).trans hfull
  have hm32_val : ∫ u in D_n, (13824 / √(n : ℝ)) * ‖(0 : ℂ) - u‖ ^ (-(3 / 2 : ℝ))
        ∂TauCeti.Probability.circularLaw ≤
      (13824 * 5) / √(n : ℝ) := by
    have hfull : ∫ u : ℂ, (13824 / √(n : ℝ)) * ‖(0 : ℂ) - u‖ ^ (-(3 / 2 : ℝ))
          ∂TauCeti.Probability.circularLaw ≤ (13824 * 5) / √(n : ℝ) := by
      rw [integral_const_mul]
      have h := integral_norm_sub_neg_rpow_circularLaw_le (by norm_num : (0 : ℝ) ≤ 3 / 2)
        (by norm_num : (3 / 2 : ℝ) < 2) 0
      rw [ite_eq_right (by norm_num : (3 / 2 : ℝ) ≠ 0)] at h
      have hpow_le : (2 : ℝ) ^ (((3 / 2 : ℝ) - 2) / (3 / 2 : ℝ)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num)
      calc (13824 / √(n : ℝ)) *
            ∫ u : ℂ, ‖(0 : ℂ) - u‖ ^ (-(3 / 2 : ℝ)) ∂TauCeti.Probability.circularLaw
          ≤ (13824 / √(n : ℝ)) * 5 := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = (13824 * 5) / √(n : ℝ) := by ring
    exact (setIntegral_le_integral hm32_int
      (Filter.Eventually.of_forall fun u ↦ by positivity)).trans hfull
  have hg_val : P.real {ω | X 0 ω ∈ D_n} - (9 + 81 * 3 + 13824 * 5) / √(n : ℝ) ≤
      ∫ u in D_n, g_lb u ∂TauCeti.Probability.circularLaw := by
    dsimp only [g_lb]
    have h1m1 : IntegrableOn
        (fun u : ℂ ↦ 1 - 9 / √(n : ℝ) - (81 / √(n : ℝ)) * ‖(0 : ℂ) - u‖ ^ (-1 : ℝ))
        D_n TauCeti.Probability.circularLaw := h1_int.integrableOn.sub hm1_int.integrableOn
    rw [integral_sub h1m1 hm32_int.integrableOn,
      integral_sub h1_int.integrableOn hm1_int.integrableOn, setIntegral_const, smul_eq_mul,
      mul_comm]
    have hD_c_eq : TauCeti.Probability.circularLaw.real D_n = P.real {ω | X 0 ω ∈ D_n} := by
      have hpre : {ω | X 0 ω ∈ D_n} = X 0 ⁻¹' D_n := rfl
      rw [hpre, Measure.real, Measure.real, ← hmap0,
        Measure.map_apply_of_aemeasurable (hX_aem 0) hD_meas]
    rw [hD_c_eq, mul_sub, mul_one]
    have hD_le1 : P.real {ω | X 0 ω ∈ D_n} ≤ 1 := measureReal_le_one
    have h9 : P.real {ω | X 0 ω ∈ D_n} * (9 / √(n : ℝ)) ≤ 9 / √(n : ℝ) := by
      calc P.real {ω | X 0 ω ∈ D_n} * (9 / √(n : ℝ)) ≤ 1 * (9 / √(n : ℝ)) :=
            mul_le_mul_of_nonneg_right hD_le1 (by positivity)
        _ = 9 / √(n : ℝ) := one_mul _
    rw [show (9 + 3 * 81 + 13824 * 5 : ℝ) / √(n : ℝ) =
        9 / √(n : ℝ) + (81 * 3) / √(n : ℝ) + (13824 * 5) / √(n : ℝ) by ring]
    linarith
  have hnum_le : P.real {ω | X 0 ω ∈ D_n} - (9 + 81 * 3 + 13824 * 5) / √(n : ℝ) ≤
      P.real ({ω | X 0 ω ∈ D_n} ∩
        {ω | ∃! ξ ∈ Metric.ball (X 0 ω) r, (randomRootPoly X n ω).derivative.IsRoot ξ}) :=
    hg_val.trans (hset_mono.trans (hfubini.symm.le.trans (measureReal_mono hsub_ev)))
  change 1 - C / √(n : ℝ) ≤
    (P[|{ω | X 0 ω ∈ D_n}]).real
      {ω | ∃! ξ ∈ Metric.ball (X 0 ω) r, (randomRootPoly X n ω).derivative.IsRoot ξ}
  rw [cond_real_apply_of_nullMeasurable (s := {ω | X 0 ω ∈ D_n})
      ((hX_aem 0).nullMeasurable hD_meas), le_div_iff₀ hD_pos']
  have hC_mul : (9 + 81 * 3 + 13824 * 5 : ℝ) ≤ C * P.real {ω | X 0 ω ∈ D_n} := by
    dsimp only [C]; nlinarith
  calc (1 - C / √(n : ℝ)) * P.real {ω | X 0 ω ∈ D_n}
      = P.real {ω | X 0 ω ∈ D_n} - (C * P.real {ω | X 0 ω ∈ D_n}) / √(n : ℝ) := by ring
    _ ≤ P.real {ω | X 0 ω ∈ D_n} - (9 + 81 * 3 + 13824 * 5) / √(n : ℝ) := by
        gcongr
    _ ≤ P.real ({ω | X 0 ω ∈ D_n} ∩
          {ω | ∃! ξ ∈ Metric.ball (X 0 ω) r, (randomRootPoly X n ω).derivative.IsRoot ξ}) := hnum_le

/-- All-`n ≥ 1` form of Lemma 3.2. -/
theorem cond_real_existsUnique_criticalPoint_ball_of_one_le :
    ∃ C > 0,
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {X : ℕ → Ω → ℂ}, iIndepFun X P →
        (∀ j : ℕ, IdentDistrib (X j) (X 0) P P) →
        P.map (X 0) = TauCeti.Probability.circularLaw →
        ∀ n : ℕ, 1 ≤ n →
          let D_n : Set ℂ :=
            {z : ℂ | 3 / (n : ℝ) ^ (1 / 4 : ℝ) < ‖z‖ ∧ ‖z‖ ≤ 1 - 1 / √(n : ℝ)}
          1 - C / √(n : ℝ) ≤
            (P[|{ω | X 0 ω ∈ D_n}]).real
              {ω | ∃! ξ ∈ Metric.ball (X 0 ω) ((n : ℝ) ^ (-(3 / 4 : ℝ))),
                (randomRootPoly X n ω).derivative.IsRoot ξ} := by
  obtain ⟨C₀, hC₀, N₀, hmain⟩ := cond_real_existsUnique_criticalPoint_ball
  refine ⟨max C₀ √(N₀ : ℝ), lt_of_lt_of_le hC₀ (le_max_left _ _), ?_⟩
  intro Ω _ P _ X hind hident hmap0 n hn D_n
  by_cases hn_ge : N₀ ≤ n
  · have h := hmain hind hident hmap0 n hn_ge
    have hsqrt_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
    have hc : C₀ / √(n : ℝ) ≤ max C₀ √(N₀ : ℝ) / √(n : ℝ) :=
      div_le_div_of_nonneg_right (le_max_left _ _) hsqrt_pos.le
    linarith
  · have hn_lt : (n : ℝ) ≤ (N₀ : ℝ) := by exact_mod_cast (not_le.mp hn_ge).le
    have hsqrt_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
    have hsqrt_le : √(n : ℝ) ≤ √(N₀ : ℝ) := Real.sqrt_le_sqrt hn_lt
    have hle1 : √(n : ℝ) ≤ max C₀ √(N₀ : ℝ) := hsqrt_le.trans (le_max_right _ _)
    have hdiv1 : 1 ≤ max C₀ √(N₀ : ℝ) / √(n : ℝ) := (one_le_div hsqrt_pos).mpr hle1
    linarith [measureReal_nonneg (μ := P[|{ω | X 0 ω ∈ D_n}])
      (s := {ω | ∃! ξ ∈ Metric.ball (X 0 ω) ((n : ℝ) ^ (-(3 / 4 : ℝ))),
        (randomRootPoly X n ω).derivative.IsRoot ξ})]

/-- Active `[Nontrivial]` non-vacuity witness for Lemma 3.2 on the canonical
infinite-product `circularLaw` probability space `(ℕ → ℂ, infinitePi circularLaw)`. -/
theorem exists_pairing_witness :
    Nontrivial ℂ ∧
      ∃ (P : Measure (ℕ → ℂ)) (X : ℕ → (ℕ → ℂ) → ℂ) (C : ℝ) (N₀ : ℕ),
        IsProbabilityMeasure P ∧ iIndepFun X P ∧
        (∀ j : ℕ, IdentDistrib (X j) (X 0) P P) ∧
        P.map (X 0) = TauCeti.Probability.circularLaw ∧
        0 < C ∧ ∀ n ≥ N₀,
          let D_n : Set ℂ :=
            {z : ℂ | 3 / (n : ℝ) ^ (1 / 4 : ℝ) < ‖z‖ ∧ ‖z‖ ≤ 1 - 1 / √(n : ℝ)}
          0 < P.real {ω | X 0 ω ∈ D_n} ∧
          1 - C / √(n : ℝ) ≤
            (P[|{ω | X 0 ω ∈ D_n}]).real
              {ω | ∃! ξ ∈ Metric.ball (X 0 ω) ((n : ℝ) ^ (-(3 / 4 : ℝ))),
                (randomRootPoly X n ω).derivative.IsRoot ξ} := by
  let P : Measure (ℕ → ℂ) := Measure.infinitePi (fun _ : ℕ ↦ TauCeti.Probability.circularLaw)
  let X : ℕ → (ℕ → ℂ) → ℂ := fun j ω ↦ ω j
  have hprob : IsProbabilityMeasure P := inferInstance
  have hind : iIndepFun X P :=
    iIndepFun_infinitePi (X := fun _ (x : ℂ) ↦ x) (fun _ ↦ measurable_id)
  have hmap : ∀ j : ℕ, P.map (X j) = TauCeti.Probability.circularLaw :=
    Measure.infinitePi_map_eval _
  have hident : ∀ j : ℕ, IdentDistrib (X j) (X 0) P P := fun j ↦
    ⟨(measurable_pi_apply j).aemeasurable, (measurable_pi_apply 0).aemeasurable, by
      rw [hmap j, hmap 0]⟩
  obtain ⟨C, hC, N₀, hmain⟩ := cond_real_existsUnique_criticalPoint_ball
  refine ⟨inferInstance, P, X, C, max N₀ 625, hprob, hind, hident, hmap 0, hC, fun n hn ↦ ?_⟩
  intro D_n
  have hn625 : 625 ≤ n := le_of_max_le_right hn
  have hD_pos : 0 < P.real {ω | X 0 ω ∈ D_n} := by
    have hpre : {ω | X 0 ω ∈ D_n} = X 0 ⁻¹' D_n := rfl
    rw [hpre, Measure.real,
      ← Measure.map_apply (measurable_pi_apply 0) (measurableSet_upperAnnulus n), hmap 0,
      ← Measure.real]
    exact lt_of_lt_of_le (by norm_num) (circularLaw_real_upperAnnulus_ge_half hn625)
  exact ⟨hD_pos, hmain hind hident (hmap 0) n (le_of_max_le_left hn)⟩

end

end Papers.arxiv_2306_10795
