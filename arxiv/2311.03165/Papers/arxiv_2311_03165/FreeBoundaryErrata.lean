module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julieta Bollati, Adriana C. Briozzo,
   Stanislav N. Kharin, Targyn A. Nauryz, "Mathematical model of thermal phenomena of closure
   electrical contact with Joule heat source and nonlinear thermal coefficients",
   arXiv:2311.03165, https://arxiv.org/abs/2311.03165, DOI:
   https://doi.org/10.1016/j.ijnonlinmec.2023.104568. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_03165.FreeBoundary

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Counterexamples to Statement Discrepancies for Free-Boundary Envelopes in `arXiv:2311.03165`

Compiling counterexamples satisfying all standing assumptions of Section 3 of Bollati–Briozzo–
Kharin–Nauryz (`arXiv:2311.03165`,
`BoBrKhaNa-Arxiv-6-11-2023-JouleSource.tex`, lines 851–903) for the
printed free-boundary envelope bounds and endpoint conditions.

## Main declarations

* **Printed envelopes**: `StefanJoule.upperBoundZ1Printed` (`_def`),
  `StefanJoule.lowerBoundZ2Printed` (`_def`).
* **Printed upper-envelope counterexample**: `StefanJoule.upperBoundZ1Printed_counterexample`
  (refuting `\label{existencia-xi}`, line 864, at `\xi = 10`).
* **Printed lower-envelope and lower-endpoint counterexamples**:
  `StefanJoule.lowerBoundZ2Printed_counterexample` (refuting `\label{existencia-xi}`, line 865, at
  `\xi = 1`),
  `StefanJoule.cotaZ2Printed_counterexample` (refuting free-boundary existence under
  `\eqref{cota-Z2-alpha0}`).
* **Non-strict lower-endpoint sharpness counterexample**: `StefanJoule.nonstrict_Z2_counterexample`
  (showing `M \alpha_0^3 = \mathcal{Z}_2^{\mathrm{rep}}(\alpha_0)` can leave
  `\mathcal{Z}(\xi) < M \xi^3` for `\xi > \alpha_0`, with no solution in `(\alpha_0, \hat{\xi})`).

## Source correspondence

`BoBrKhaNa-Arxiv-6-11-2023-JouleSource.tex`:
* `\label{existencia-xi}` (line 864): `StefanJoule.upperBoundZ1Printed`,
  `StefanJoule.upperBoundZ1Printed_counterexample`.
* `\label{existencia-xi}` (line 865): `StefanJoule.lowerBoundZ2Printed`,
  `StefanJoule.lowerBoundZ2Printed_counterexample`.
* `\eqref{cota-Z2-alpha0}` and `\label{existencia-xi}` (lines 856–902):
  `StefanJoule.cotaZ2Printed_counterexample`, `StefanJoule.nonstrict_Z2_counterexample`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2311_03165
namespace StefanJoule

/-! ### Printed envelope definitions -/

/-- Printed upper envelope $\mathcal{Z}_1(\xi)$ placing `1 / L_m` in front of both `1 / \alpha_0`
and the solid-phase second term. -/
def upperBoundZ1Printed (a k Pstar K_M L_M L_m N_M α₀ xiHat ξ : ℝ) : ℝ :=
  α₀ ^ 2 * Pstar + (K_M * k ^ 2 / (16 * a ^ 2 * Real.pi ^ 2 * L_m)) *
    (1 / α₀ + L_M / (ξ * (1 - gaussianRatio (a * xiHat * √(N_M / L_m)))))

/-- Defining formula for `StefanJoule.upperBoundZ1Printed`. -/
theorem upperBoundZ1Printed_def (a k Pstar K_M L_M L_m N_M α₀ xiHat ξ : ℝ) :
    upperBoundZ1Printed a k Pstar K_M L_M L_m N_M α₀ xiHat ξ =
      α₀ ^ 2 * Pstar + (K_M * k ^ 2 / (16 * a ^ 2 * Real.pi ^ 2 * L_m)) *
        (1 / α₀ + L_M / (ξ * (1 - gaussianRatio (a * xiHat * √(N_M / L_m))))) := rfl

/-- Printed lower envelope $\mathcal{Z}_2(\xi)$ omitting the exponent `2` on `\alpha_0` and the
minus sign inside the exponential. -/
def lowerBoundZ2Printed (a Pstar L_M L_m N_M α₀ ξ : ℝ) : ℝ :=
  α₀ * Pstar * Real.exp (a ^ 2 * (N_M / L_m) * (ξ ^ 2 - α₀ ^ 2)) -
    L_M * ξ / (1 - gaussianRatio (a * ξ * √(N_M / L_m)))

/-- Defining formula for `StefanJoule.lowerBoundZ2Printed`. -/
theorem lowerBoundZ2Printed_def (a Pstar L_M L_m N_M α₀ ξ : ℝ) :
    lowerBoundZ2Printed a Pstar L_M L_m N_M α₀ ξ =
      α₀ * Pstar * Real.exp (a ^ 2 * (N_M / L_m) * (ξ ^ 2 - α₀ ^ 2)) -
        L_M * ξ / (1 - gaussianRatio (a * ξ * √(N_M / L_m))) := rfl

/-! ### Private analytic and threshold helpers -/

private lemma gaussianRatio_lt_szarekWerner {x : ℝ} (hx : 0 < x) :
    gaussianRatio x < 4 * x / (3 * x + √(x ^ 2 + 4)) := by
  have hy0 : 0 < √2 * x := by positivity
  have hy : -1 < √2 * x := by linarith only [hy0]
  have hm := ProbabilityTheory.millsRatio_lt_szarekWerner hy
  have hs2 : 0 < √2 := Real.sqrt_pos.mpr two_pos
  have hsqrt_eq : √((√2 * x) ^ 2 + 8) = √2 * √(x ^ 2 + 4) := by
    rw [← Real.sqrt_mul zero_le_two, mul_add, mul_pow, Real.sq_sqrt zero_le_two]; ring_nf
  have hmul := mul_lt_mul_of_pos_left hm (mul_pos hs2 hx)
  rw [← gaussianRatio_eq_mul_millsRatio] at hmul
  refine hmul.trans_eq ?_; rw [hsqrt_eq]; field_simp [hs2.ne']

private lemma lt_xiBar1Rep_of_lt_one {a k Pstar N_M L_m K_M Ntilde₁ Ltilde₁ Ktilde₁ α₀ z : ℝ}
    (ha : 0 < a) (hP : 0 < Pstar) (hLm : 0 < L_m) (hNM : 0 < N_M) (hKM : 0 ≤ K_M)
    (hNt : 0 ≤ Ntilde₁) (hLt : 0 < Ltilde₁) (hKt : 0 ≤ Ktilde₁) (hα₀ : 0 < α₀) (hz : α₀ ≤ z)
    (hε : epsilon1Rep a k Pstar N_M L_m K_M Ntilde₁ Ltilde₁ Ktilde₁ α₀ z < 1) :
    z < xiBar1Rep a k Pstar N_M L_m K_M Ntilde₁ Ltilde₁ Ktilde₁ α₀ :=
  ((strictMonoOn_epsilon1Rep (a := a) (k := k) hP hLm hNM.le hKM hNt hLt hKt hα₀).lt_iff_lt hz
    (xiBar1Rep_gt (k := k) ha hP hLm hNM hKM hNt hLt hKt hα₀).le).mp
    (hε.trans_eq (epsilon1Rep_xiBar1Rep (k := k) ha hP hLm hNM hKM hNt hLt hKt hα₀).symm)

private lemma xiBar1Rep_lt_of_one_lt {a k Pstar N_M L_m K_M Ntilde₁ Ltilde₁ Ktilde₁ α₀ z : ℝ}
    (ha : 0 < a) (hP : 0 < Pstar) (hLm : 0 < L_m) (hNM : 0 < N_M) (hKM : 0 ≤ K_M)
    (hNt : 0 ≤ Ntilde₁) (hLt : 0 < Ltilde₁) (hKt : 0 ≤ Ktilde₁) (hα₀ : 0 < α₀) (hz : α₀ ≤ z)
    (hε : 1 < epsilon1Rep a k Pstar N_M L_m K_M Ntilde₁ Ltilde₁ Ktilde₁ α₀ z) :
    xiBar1Rep a k Pstar N_M L_m K_M Ntilde₁ Ltilde₁ Ktilde₁ α₀ < z :=
  ((strictMonoOn_epsilon1Rep (a := a) (k := k) hP hLm hNM.le hKM hNt hLt hKt hα₀).lt_iff_lt
    (xiBar1Rep_gt (k := k) ha hP hLm hNM hKM hNt hLt hKt hα₀).le hz).mp
    ((epsilon1Rep_xiBar1Rep (k := k) ha hP hLm hNM hKM hNt hLt hKt hα₀).symm ▸ hε)

private lemma epsilon2Rep_alpha0_and_lt_xiBar2Rep
    {a k K_M L_M L_m N_M N_m Ntilde₂ Ltilde₂ Ktilde₂ α₀ z : ℝ}
    (ha : 0 < a) (hα₀ : 0 < α₀) (hKM : 0 ≤ K_M) (hLM : 0 < L_M) (hLm : 0 < L_m)
    (hNM : 0 < N_M) (hNm : 0 < N_m) (hLt : 0 ≤ Ltilde₂)
    (hpos : 0 < L_M * Ntilde₂ + N_M * Ltilde₂) (hz : α₀ ≤ z)
    (hε : epsilon2Rep a k K_M L_M L_m N_M N_m Ntilde₂ Ltilde₂ Ktilde₂ α₀ z < 1) :
    epsilon2Rep a k K_M L_M L_m N_M N_m Ntilde₂ Ltilde₂ Ktilde₂ α₀ α₀ < 1 ∧
      z < xiBar2Rep a k K_M L_M L_m N_M N_m Ntilde₂ Ltilde₂ Ktilde₂ α₀ := by
  have hmono := strictMonoOn_epsilon2Rep (k := k) (Ktilde₂ := Ktilde₂)
    ha hα₀ hKM hLM hLm hNM hNm hLt hpos
  have hε₀ : epsilon2Rep a k K_M L_M L_m N_M N_m Ntilde₂ Ltilde₂ Ktilde₂ α₀ α₀ < 1 := by
    rcases hz.eq_or_lt with rfl | hlt
    · exact hε
    · exact (hmono Set.self_mem_Ici hz hlt).trans hε
  exact ⟨hε₀, (hmono.lt_iff_lt hz (xiBar2Rep_gt (k := k) (Ktilde₂ := Ktilde₂)
    ha hα₀ hKM hLM hLm hNM hNm hLt hpos hε₀).le).mp
    (hε.trans_eq (epsilon2Rep_xiBar2Rep (k := k) (Ktilde₂ := Ktilde₂)
      ha hα₀ hKM hLM hLm hNM hNm hLt hpos hε₀).symm)⟩

private lemma epsilon2Rep_k0_lt_one {a K_M L_M L_m N_M N_m Ntilde₂ Ltilde₂ Ktilde₂ α₀ z : ℝ}
    (hLM : 0 < L_M) (hLm : 0 < L_m)
    (hbd : 2 * L_M * ((L_M ^ 2 / (2 * L_m ^ 2 * N_m)) * (L_M * Ntilde₂ + N_M * Ltilde₂) +
        Ltilde₂) < L_m ^ 2 * (1 - gaussianRatio (a * z * √(N_M / L_m))))
    (hcoeff : 0 ≤ (L_M ^ 2 / (2 * L_m ^ 2 * N_m)) * (L_M * Ntilde₂ + N_M * Ltilde₂)) :
    epsilon2Rep a 0 K_M L_M L_m N_M N_m Ntilde₂ Ltilde₂ Ktilde₂ α₀ z < 1 := by
  rw [epsilon2Rep_def, tildePhi2Rep_def]
  have hg1_le : gaussianRatio (a * z * √(N_m / L_M)) ≤ 1 := (gaussianRatio_lt_one _).le
  have h1 : gaussianRatio (a * z * √(N_m / L_M)) *
        (L_M ^ 2 / (2 * L_m ^ 2 * N_m)) * (L_M * Ntilde₂ + N_M * Ltilde₂) ≤
      (L_M ^ 2 / (2 * L_m ^ 2 * N_m)) * (L_M * Ntilde₂ + N_M * Ltilde₂) := by
    rw [mul_assoc]; exact mul_le_of_le_one_left hcoeff hg1_le
  have hnum_le := mul_le_mul_of_nonneg_left (by linarith only [h1] :
    gaussianRatio (a * z * √(N_m / L_M)) * (L_M ^ 2 / (2 * L_m ^ 2 * N_m)) *
      (L_M * Ntilde₂ + N_M * Ltilde₂) + Ltilde₂ ≤
    (L_M ^ 2 / (2 * L_m ^ 2 * N_m)) * (L_M * Ntilde₂ + N_M * Ltilde₂) + Ltilde₂)
    (by linarith only [hLM] : 0 ≤ 2 * L_M)
  have hden_pos : 0 < L_m ^ 2 * (1 - gaussianRatio (a * z * √(N_M / L_m))) :=
    mul_pos (sq_pos_of_pos hLm) (one_sub_gaussianRatio_pos _)
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, zero_mul,
    mul_zero, zero_add, add_zero, mul_one]
  exact (div_lt_one hden_pos).mpr (hnum_le.trans_lt hbd)

private lemma integE1_const (a cN cL α₀ η : ℝ) (u₁ : ℝ → ℝ) :
    integE1 a (fun _ ↦ cN) (fun _ ↦ cL) α₀ u₁ η =
      Real.exp (-a ^ 2 * (cN / cL) * (η ^ 2 - α₀ ^ 2)) := by
  rw [integE1_def]; congr 1
  rw [show (fun v : ℝ ↦ v * (cN / cL)) = fun v ↦ (cN / cL) * v by ext v; ring,
    intervalIntegral.integral_const_mul, integral_id]; ring

private lemma integE1_const_le_one {a cN cL α₀ s : ℝ} (hcN : 0 ≤ cN) (hcL : 0 < cL)
    (hα₀ : 0 ≤ α₀) (hαs : α₀ ≤ s) (u₁ : ℝ → ℝ) :
    integE1 a (fun _ ↦ cN) (fun _ ↦ cL) α₀ u₁ s ≤ 1 := by
  rw [integE1_const, Real.exp_le_one_iff]
  have hsq : 0 ≤ s ^ 2 - α₀ ^ 2 := sub_nonneg.mpr (pow_le_pow_left₀ hα₀ hαs 2)
  have hc : 0 ≤ a ^ 2 * (cN / cL) := by positivity
  nlinarith only [hc, hsq]

private lemma phi2Inf_const_zero (a k : ℝ) (N₂ L₂ : ℝ → ℝ) (ξ : ℝ) (u₂ : ℝ → ℝ) :
    phi2Inf a k N₂ L₂ (fun _ ↦ 0) ξ u₂ = 0 := by rw [phi2Inf_def]; simp

private lemma sixteen_pi_sq_ge : (144 : ℝ) ≤ 16 * Real.pi ^ 2 := by
  have h := Real.pi_gt_three; nlinarith only [h]

private lemma sqrt_one_tenth_lt : √((1 : ℝ) / 10) < 1 / 3 := by
  rw [show (1 / 3 : ℝ) = √((1 / 3) ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

private lemma two_pow_le_exp_nat (n : ℕ) : (2 : ℝ) ^ n ≤ Real.exp n := by
  have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1 : ℝ)]
  calc (2 : ℝ) ^ n ≤ (Real.exp 1) ^ n := pow_le_pow_left₀ (by norm_num) h2e n
    _ = Real.exp ((n : ℕ) * 1) := (Real.exp_nat_mul 1 n).symm
    _ = Real.exp n := by simp

private lemma exp_two_lt_nine : Real.exp 2 < 9 := by
  calc Real.exp 2 = Real.exp ((2 : ℕ) * 1) := by norm_num
    _ = (Real.exp 1) ^ 2 := Real.exp_nat_mul 1 2
    _ < 3 ^ 2 := pow_lt_pow_left₀ Real.exp_one_lt_three (Real.exp_pos 1).le (by norm_num)
    _ = 9 := by norm_num

private lemma one_sub_gaussianRatio_one_bounds :
    (3 / 13 : ℝ) < 1 - gaussianRatio 1 ∧ 1 / (1 - gaussianRatio 1) < 13 / 3 := by
  have hsw := gaussianRatio_lt_szarekWerner one_pos
  have hsqrt5 : (22 / 10 : ℝ) < √(1 ^ 2 + 4) := Real.lt_sqrt_of_sq_lt (by norm_num)
  rw [mul_one, mul_one] at hsw
  have hdiv : 4 / (3 + √(1 ^ 2 + 4)) < 4 / (3 + 22 / 10 : ℝ) :=
    div_lt_div_of_pos_left (by norm_num) (by norm_num) (by linarith only [hsqrt5])
  have hg1 : gaussianRatio 1 < 10 / 13 := hsw.trans (hdiv.trans_eq (by norm_num))
  have h1g : (3 / 13 : ℝ) < 1 - gaussianRatio 1 := by linarith only [hg1]
  exact ⟨h1g, (div_lt_div_of_pos_left one_pos (by norm_num) h1g).trans_eq (by norm_num)⟩

/-! ### Printed upper-envelope counterexample helpers -/

private lemma errata1_epsilon1_eleven_lt_one :
    epsilon1Rep (1 / 100) 3 1 1 10 1 30 (1 / 100000) (1 / 100000) 1 11 < 1 := by
  have harg : (1 / 100 : ℝ) ^ 2 * (1 / 10) * (11 ^ 2 - 1 ^ 2) = 3 / 2500 := by norm_num
  rw [epsilon1Rep_def, tildeChi1_def, tildePhi1Rep_def, harg]
  have hchi_le : 2 * (1 : ℝ) ^ 2 * 1 *
      (((1 / 100) ^ 2 / 10) * (30 / 10 + 1 * (1 / 100000) / 10 ^ 2) *
          (11 + 1 ^ 2 / 11 - 2 * 1) +
        (1 / 100000 / 10 ^ 2) * (1 / 1 - 1 / 11)) ≤ 1 / 1000 := by norm_num
  have hE_pos := Real.exp_pos (3 / 2500 : ℝ)
  have hE_le : Real.exp (3 / 2500) ≤ 250 / 247 := by
    have h1 : (2497 / 2500 : ℝ) ≤ (Real.exp (3 / 2500))⁻¹ := by
      rw [← Real.exp_neg]; linarith only [Real.add_one_le_exp (-(3 / 2500 : ℝ))]
    have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < 2497 / 2500) h1
    rw [inv_inv] at hinv; norm_num at hinv; linarith only [hinv]
  have hE_sq : Real.exp (3 / 2500) ^ 2 ≤ 105 / 100 := by nlinarith only [hE_pos, hE_le]
  have hc1_le : ((3 : ℝ) ^ 2 / (16 * (1 / 100) ^ 2 * Real.pi ^ 2)) * (1 / 10) * (1 / 100) ^ 2 *
      (30 / 10 + 1 * (1 / 100000) / 10 ^ 2) ≤ 1 / 50 := by
    have hdiv : (9 : ℝ) * (3 + 1 / 10000000) / (16 * Real.pi ^ 2 * 10) ≤
        (9 : ℝ) * (3 + 1 / 10000000) / (16 * 9 * 10) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith only [sixteen_pi_sq_ge])
    rw [show ((3 : ℝ) ^ 2 / (16 * (1 / 100) ^ 2 * Real.pi ^ 2)) * (1 / 10) * (1 / 100) ^ 2 *
        (30 / 10 + 1 * (1 / 100000) / 10 ^ 2) =
        (9 : ℝ) * (3 + 1 / 10000000) / (16 * Real.pi ^ 2 * 10) by
      field_simp [Real.pi_ne_zero]; ring]
    exact hdiv.trans (by norm_num)
  have hc2_le : ((3 : ℝ) ^ 2 / (16 * (1 / 100) ^ 2 * Real.pi ^ 2)) *
      (1 * (1 / 100000) / 10 ^ 2 + (1 / 100000) / 10) ≤ 1 / 1000 := by
    rw [show ((3 : ℝ) ^ 2 / (16 * (1 / 100) ^ 2 * Real.pi ^ 2)) *
        (1 * (1 / 100000) / 10 ^ 2 + (1 / 100000) / 10) =
        (90000 * (11 / 10000000 : ℝ)) / (16 * Real.pi ^ 2) by ring]
    exact (div_le_div_of_nonneg_left (by norm_num) (by norm_num) sixteen_pi_sq_ge).trans
      (by norm_num)
  have hlog11_lt : Real.log 11 < 4 := (Real.log_lt_iff_lt_exp (by norm_num)).mpr
    ((by norm_num : (11 : ℝ) < 2 ^ (4 : ℕ)).trans_le (by simpa using two_pow_le_exp_nat 4))
  have hlog_neg := Real.log_nonpos (by norm_num : (0 : ℝ) ≤ 1 / 11) (by norm_num : (1 : ℝ) / 11 ≤ 1)
  have hlog_inv : -(4 : ℝ) < Real.log ((1 : ℝ) / 11) := by
    rw [one_div, Real.log_inv]; linarith only [hlog11_lt]
  have hp1 := mul_le_mul (mul_le_mul hc1_le hE_le hE_pos.le (by norm_num))
    (by linarith only [hlog_neg] :
      Real.log ((1 : ℝ) / 11) + 11 / 1 + 1 / 11 - 1 ^ 2 / (2 * 11 ^ 2) - 3 / 2 ≤ 10)
    (by linarith only [hlog_inv]) (by norm_num)
  have hp2 : ((3 : ℝ) ^ 2 / (16 * (1 / 100) ^ 2 * Real.pi ^ 2)) *
      (1 * (1 / 100000) / 10 ^ 2 + (1 / 100000) / 10) * Real.exp (3 / 2500) *
      (1 / (2 * (1 : ℝ) ^ 2) + 1 / (2 * 11 ^ 2) - 1 / (1 * 11)) ≤ 1 / 100 := by
    rw [show 1 / (2 * (1 : ℝ) ^ 2) + 1 / (2 * 11 ^ 2) - 1 / (1 * 11) = 100 / 242 by norm_num]
    linarith only [mul_le_mul_of_nonneg_right (mul_le_mul hc2_le hE_le hE_pos.le (by norm_num))
      (by norm_num : (0 : ℝ) ≤ 100 / 242)]
  have hlog_ub : Real.log ((11 : ℝ) / 1) ≤ 10 := by
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 11 / 1)]
  have hl2 : (2 : ℝ) < Real.log (11 / 1) := by
    rw [div_one, Real.lt_log_iff_exp_lt (by norm_num)]; exact exp_two_lt_nine.trans (by norm_num)
  have hp3 := mul_le_mul (mul_le_mul hc1_le hE_sq (sq_nonneg _) (by norm_num))
    (by linarith only [hlog_ub] :
      Real.log ((11 : ℝ) / 1) - 1 ^ 2 / (2 * 11 ^ 2) - 3 / 2 + 2 * 1 / 11 ≤ 9)
    (by linarith only [hl2]) (by norm_num)
  linarith only [hchi_le, hp1, hp2, hp3]

private lemma errata1_one_lt_epsilon1_eighty :
    1 < epsilon1Rep (1 / 100) 3 1 1 10 1 30 (1 / 100000) (1 / 100000) 1 80 := by
  rw [epsilon1Rep_def]
  have hchi_term_nn : 0 ≤ 2 * (1 : ℝ) ^ 2 * 1 * tildeChi1 (1 / 100) 1 10 30 (1 / 100000) 1 80 :=
    mul_nonneg (by norm_num) (tildeChi1_nonneg (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num))
  rw [tildePhi1Rep_def,
    show (1 / 100 : ℝ) ^ 2 * (1 / 10) * (80 ^ 2 - 1 ^ 2) = 6399 / 100000 by norm_num]
  have hE_ge : (1 + 6399 / 100000 : ℝ) ≤ Real.exp (6399 / 100000) := by
    linarith only [Real.add_one_le_exp (6399 / 100000 : ℝ)]
  have hlog80_lt : Real.log 80 < 7 := (Real.log_lt_iff_lt_exp (by norm_num)).mpr
    ((by norm_num : (80 : ℝ) < 2 ^ (7 : ℕ)).trans_le (by simpa using two_pow_le_exp_nat 7))
  have ht1_ge : (71 : ℝ) ≤
      Real.log ((1 : ℝ) / 80) + 80 / 1 + 1 / 80 - 1 ^ 2 / (2 * 80 ^ 2) - 3 / 2 := by
    rw [one_div, Real.log_inv]; linarith only [hlog80_lt]
  have h2 : (0 : ℝ) ≤ 1 / (2 * 1 ^ 2) + 1 / (2 * 80 ^ 2) - 1 / (1 * 80) := by norm_num
  have ht2_nn : 0 ≤ ((3 : ℝ) ^ 2 / (16 * (1 / 100) ^ 2 * Real.pi ^ 2)) *
      (1 * (1 / 100000) / 10 ^ 2 + (1 / 100000) / 10) * Real.exp (6399 / 100000) *
      (1 / (2 * 1 ^ 2) + 1 / (2 * 80 ^ 2) - 1 / (1 * 80)) := by positivity [Real.pi_pos]
  have hl : (2 : ℝ) < Real.log (80 / 1) := by
    rw [div_one, Real.lt_log_iff_exp_lt (by norm_num)]; exact exp_two_lt_nine.trans (by norm_num)
  have h3 : (0 : ℝ) ≤ Real.log (80 / 1) - 1 ^ 2 / (2 * 80 ^ 2) - 3 / 2 + 2 * 1 / 80 := by
    linarith only [hl]
  have ht3_nn : 0 ≤ ((3 : ℝ) ^ 2 / (16 * (1 / 100) ^ 2 * Real.pi ^ 2)) * (1 / 10) *
      (1 / 100) ^ 2 * (30 / 10 + 1 * (1 / 100000) / 10 ^ 2) * Real.exp (6399 / 100000) ^ 2 *
      (Real.log ((80 : ℝ) / 1) - 1 ^ 2 / (2 * 80 ^ 2) - 3 / 2 + 2 * 1 / 80) := by
    positivity [Real.pi_pos]
  have hc1_ge : (27 : ℝ) / (160 * 3.15 ^ 2) ≤
      ((3 : ℝ) ^ 2 / (16 * (1 / 100) ^ 2 * Real.pi ^ 2)) * (1 / 10) * (1 / 100) ^ 2 *
        (30 / 10 + 1 * (1 / 100000) / 10 ^ 2) := by
    have hpi2 := pow_lt_pow_left₀ Real.pi_lt_d2 Real.pi_pos.le (by norm_num : 2 ≠ 0)
    have h1 : (27 : ℝ) / (160 * 3.15 ^ 2) ≤ 27 / (160 * Real.pi ^ 2) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity [Real.pi_pos])
        (by linarith only [hpi2])
    rw [show ((3 : ℝ) ^ 2 / (16 * (1 / 100) ^ 2 * Real.pi ^ 2)) * (1 / 10) * (1 / 100) ^ 2 *
        (30 / 10 + 1 * (1 / 100000) / 10 ^ 2) =
        27 / (160 * Real.pi ^ 2) + 9 / (1600000000 * Real.pi ^ 2) by
      field_simp [Real.pi_ne_zero]; ring]
    linarith only [h1, show 0 ≤ 9 / (1600000000 * Real.pi ^ 2) by positivity [Real.pi_pos]]
  have hp1_gt := lt_of_lt_of_le (by norm_num : (1 : ℝ) < _)
    (mul_le_mul (mul_le_mul hc1_ge hE_ge (by norm_num) (by positivity [Real.pi_pos]))
      ht1_ge (by norm_num) (by positivity [Real.pi_pos]))
  linarith only [hchi_term_nn, ht2_nn, ht3_nn, hp1_gt]

private lemma errata1_epsilon2_eleven_lt_one :
    epsilon2Rep (1 / 100) 3 1 10 10 1 1 (1 / 100000) (1 / 100000) (1 / 100000) 1 11 < 1 := by
  rw [epsilon2Rep_def, tildePhi2Rep_def]
  have htp2 : 2 * (((3 : ℝ) ^ 2 / (16 * (1 / 100) ^ 2 * Real.pi ^ 2)) *
      (1 * (1 / 100000) / 10 ^ 2 + 1 * 10 * (10 * (1 / 100000) + 1 * (1 / 100000)) /
          (1 * 10 ^ 3) + (1 / 100000) / 10) / (2 * 1 ^ 2)) ≤ 1 / 100 := by
    rw [show 2 * (((3 : ℝ) ^ 2 / (16 * (1 / 100) ^ 2 * Real.pi ^ 2)) *
        (1 * (1 / 100000) / 10 ^ 2 + 1 * 10 * (10 * (1 / 100000) + 1 * (1 / 100000)) /
            (1 * 10 ^ 3) + (1 / 100000) / 10) / (2 * 1 ^ 2)) =
        (90000 * (22 / 10000000 : ℝ)) / (16 * Real.pi ^ 2) by ring]
    exact (div_le_div_of_nonneg_left (by norm_num) (by norm_num) sixteen_pi_sq_ge).trans
      (by norm_num)
  have hg1_le : gaussianRatio ((1 / 100 : ℝ) * 11 * √(1 / 10)) ≤ 1 := (gaussianRatio_lt_one _).le
  have hg2_le : gaussianRatio ((1 / 100 : ℝ) * 11 * √(1 / 10)) ≤ 11 / 150 :=
    (gaussianRatio_le_two_mul (by positivity)).trans (by nlinarith only [sqrt_one_tenth_lt])
  have hnum_le : 2 * (10 : ℝ) * (gaussianRatio ((1 / 100) * 11 * √(1 / 10)) *
      (10 ^ 2 / (2 * 10 ^ 2 * 1)) * (10 * (1 / 100000) + 1 * (1 / 100000)) + 1 / 100000) ≤
      13 / 10000 := by linarith only [hg1_le]
  have hden_ge : (50 : ℝ) ≤ 10 ^ 2 * (1 - gaussianRatio ((1 / 100) * 11 * √(1 / 10))) := by
    linarith only [hg2_le]
  have hdiv_le := (div_le_div₀ (by norm_num : (0 : ℝ) ≤ 13 / 10000) hnum_le (by norm_num)
    hden_ge).trans (by norm_num : (13 / 10000 : ℝ) / 50 ≤ 1 / 10000)
  have hfac_le : 1 + (3 : ℝ) ^ 2 * 1 / (16 * (1 / 100) ^ 2 * Real.pi ^ 2 * 10) *
      (1 / 1 ^ 2) ≤ 64 := by
    rw [show (3 : ℝ) ^ 2 * 1 / (16 * (1 / 100) ^ 2 * Real.pi ^ 2 * 10) * (1 / 1 ^ 2) =
        9000 / (16 * Real.pi ^ 2) by ring]
    linarith only [(div_le_div_of_nonneg_left (by norm_num) (by norm_num) sixteen_pi_sq_ge).trans
      (by norm_num : (9000 : ℝ) / 144 ≤ 63)]
  linarith only [htp2, mul_le_mul hdiv_le hfac_le (by positivity [Real.pi_pos]) (by norm_num)]

private lemma errata1_upperBoundZ1Printed_lt {xiHat : ℝ} (hhat_pos : 0 < xiHat)
    (hhat_80 : xiHat < 80) :
    upperBoundZ1Printed (1 / 100) 3 1 1 10 10 1 1 xiHat 10 < 198 := by
  rw [upperBoundZ1Printed_def]
  have hg_arg : (1 / 100 : ℝ) * xiHat * √(1 / 10) < 4 / 15 := by
    have hmul := mul_lt_mul (by linarith only [hhat_80] : (1 / 100 : ℝ) * xiHat < 1 / 100 * 80)
      sqrt_one_tenth_lt.le (Real.sqrt_pos.mpr (by norm_num)) (by norm_num)
    linarith only [hmul]
  have hg_le : gaussianRatio ((1 / 100 : ℝ) * xiHat * √(1 / 10)) ≤ 8 / 15 :=
    (gaussianRatio_le_two_mul (by positivity)).trans (by linarith only [hg_arg])
  have hfrac_le : (10 : ℝ) / (10 * (1 - gaussianRatio ((1 / 100) * xiHat * √(1 / 10)))) ≤
      15 / 7 :=
    (div_le_div_of_nonneg_left (by norm_num) (by norm_num)
      (by linarith only [hg_le] : (14 / 3 : ℝ) ≤ _)).trans (by norm_num)
  have hcoeff_lt : (1 : ℝ) * 3 ^ 2 / (16 * (1 / 100) ^ 2 * Real.pi ^ 2 * 10) < 125 / 2 := by
    have h9 : (144 : ℝ) < 16 * Real.pi ^ 2 := by nlinarith only [Real.pi_gt_three]
    rw [show (1 : ℝ) * 3 ^ 2 / (16 * (1 / 100) ^ 2 * Real.pi ^ 2 * 10) =
        9000 / (16 * Real.pi ^ 2) by ring]
    exact (div_lt_div_of_pos_left (by norm_num) (by norm_num) h9).trans_eq (by norm_num)
  have hden_pos : 0 < 10 * (1 - gaussianRatio ((1 / 100) * xiHat * √(1 / 10))) := by
    linarith only [hg_le]
  have hadd_pos : 0 < (1 : ℝ) / 1 +
      10 / (10 * (1 - gaussianRatio ((1 / 100) * xiHat * √(1 / 10)))) :=
    add_pos (by norm_num) (div_pos (by norm_num) hden_pos)
  have hmul1 := mul_lt_mul_of_pos_right hcoeff_lt hadd_pos
  have hmul2 : (125 / 2 : ℝ) *
      (1 / 1 + 10 / (10 * (1 - gaussianRatio ((1 / 100) * xiHat * √(1 / 10))))) ≤
      (125 / 2 : ℝ) * (1 + 15 / 7) := by nlinarith only [hfrac_le]
  linarith only [hmul1, hmul2]

private lemma errata1_freeBoundaryZ_gt {u₁ u₂ : ℝ → ℝ} (hu₂ : ContinuousOn u₂ (Set.Ici 10)) :
    (392 : ℝ) < freeBoundaryZ (1 / 100) 3 1 (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 10)
      (fun _ ↦ 10) (fun _ ↦ 1) (fun _ ↦ 0) 1 10 u₁ u₂ := by
  set N₁ : ℝ → ℝ := fun _ ↦ 1; set N₂ : ℝ → ℝ := N₁
  set L₁ : ℝ → ℝ := fun _ ↦ 10; set L₂ : ℝ → ℝ := L₁
  set K₁ : ℝ → ℝ := fun _ ↦ 1; set K₂ : ℝ → ℝ := fun _ ↦ 0
  have hsolid_lb : (-108 : ℝ) <
      (-1 + phi2Inf (1 / 100) 3 N₂ L₂ K₂ 10 u₂) / chi2Inf (1 / 100) N₂ L₂ 10 u₂ := by
    have hchi_pos := chi2Inf_pos (a := 1 / 100) (N₂ := N₂) (L₂ := L₂) (L_m := 10) (by norm_num)
      (by norm_num) (fun _ ↦ by dsimp [L₂, L₁]; norm_num) (fun _ ↦ by dsimp [N₂, N₁]; norm_num)
      hu₂ continuous_const continuous_const
    have hphi_nn := phi2Inf_nonneg (a := 1 / 100) (k := 3) (N₂ := N₂) (L₂ := L₂) (K₂ := K₂)
      (L_m := 10) (K_M := 1) (by norm_num) (by norm_num) (fun _ ↦ by dsimp [L₂, L₁]; norm_num)
      (fun _ ↦ by dsimp [N₂, N₁]; norm_num) (fun _ ↦ by dsimp [K₂]; norm_num)
      hu₂ continuous_const continuous_const continuous_const
    have hchi_ge := chi2Inf_ge (a := 1 / 100) (N_M := 1) (L_m := 10) (L_M := 10) (N₂ := N₂)
      (L₂ := L₂) (ξ := 10) (u₂ := u₂) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun _ ↦ by dsimp [L₂, L₁]; norm_num) (fun _ ↦ by dsimp [N₂, N₁]; norm_num)
      hu₂ continuous_const continuous_const
    have hg_le : gaussianRatio ((1 / 100 : ℝ) * 10 * √(1 / 10)) ≤ 1 / 15 :=
      (gaussianRatio_le_two_mul (by positivity)).trans (by nlinarith only [sqrt_one_tenth_lt])
    have hinv_le : (chi2Inf (1 / 100) N₂ L₂ 10 u₂)⁻¹ ≤ 750 / 7 :=
      (inv_anti₀ (by norm_num : (0 : ℝ) < 7 / 750) (by linarith only [hchi_ge, hg_le])).trans_eq
        (by norm_num)
    have hdiv_ge := div_le_div_of_nonneg_right (by linarith only [hphi_nn] :
      (-1 : ℝ) ≤ -1 + phi2Inf (1 / 100) 3 N₂ L₂ K₂ 10 u₂) hchi_pos.le
    linarith only [hinv_le, hdiv_ge,
      show -1 / chi2Inf (1 / 100) N₂ L₂ 10 u₂ = -(chi2Inf (1 / 100) N₂ L₂ 10 u₂)⁻¹ by ring]
  have hE_fn : ∀ η : ℝ, integE1 (1 / 100) N₁ L₁ 1 u₁ η =
      Real.exp (-(1 / 100 : ℝ) ^ 2 * (1 / 10) * (η ^ 2 - 1 ^ 2)) :=
    fun η ↦ integE1_const (1 / 100) 1 10 1 η u₁
  have hE_ξ_ge : (99901 / 100000 : ℝ) ≤ integE1 (1 / 100) N₁ L₁ 1 u₁ 10 := by
    rw [hE_fn 10, show -(1 / 100 : ℝ) ^ 2 * (1 / 10) * (10 ^ 2 - 1 ^ 2) = -99 / 100000 by norm_num]
    linarith only [Real.add_one_le_exp (-99 / 100000 : ℝ)]
  have hI_ge : (9 / 10 : ℝ) ≤ auxI (1 / 100) N₁ L₁ K₁ 1 10 u₁ := by
    rw [auxI_def, ← (integral_inv_sq (a := (1 : ℝ)) (b := 10) (by norm_num) (by norm_num)).trans
      (by norm_num : (1 : ℝ) / 1 - 1 / 10 = 9 / 10)]
    have hint1 : IntervalIntegrable (fun s : ℝ ↦ (s ^ 2)⁻¹) volume 1 10 :=
      ((continuousOn_pow 2).inv₀ fun s hs ↦ pow_ne_zero 2 (by
        rw [Set.uIcc_of_le (by norm_num : (1 : ℝ) ≤ 10)] at hs
        linarith only [hs.1])).intervalIntegrable
    have hcont : ContinuousOn (fun s : ℝ ↦ 1 / (s ^ 2 * Real.exp (-(1 / 100 : ℝ) ^ 2 * (1 / 10) *
        (s ^ 2 - 1 ^ 2)))) (Set.Icc 1 10) :=
      continuousOn_const.div ((continuousOn_pow 2).mul (Real.continuous_exp.comp
        (continuous_const.mul ((continuous_pow 2).sub continuous_const))).continuousOn) fun s hs ↦
        mul_ne_zero (pow_ne_zero 2 (by linarith only [hs.1])) (Real.exp_pos _).ne'
    have hint2 : IntervalIntegrable (fun s ↦ K₁ (u₁ s) / (s ^ 2 * integE1 (1 / 100) N₁ L₁ 1 u₁ s))
        volume 1 10 :=
      (hcont.intervalIntegrable_of_Icc (by norm_num)).congr fun s _ ↦ by
        dsimp only [K₁]; rw [hE_fn s]
    refine intervalIntegral.integral_mono_on (by norm_num) hint1 hint2 fun s hs ↦ ?_
    have hE_le := integE1_const_le_one (a := 1 / 100) (cN := 1) (cL := 10) (by norm_num)
      (by norm_num) (by norm_num) hs.1 u₁
    dsimp only [K₁]
    calc (s ^ 2)⁻¹ = 1 / (s ^ 2 * 1) := by ring
      _ ≤ 1 / (s ^ 2 * integE1 (1 / 100) N₁ L₁ 1 u₁ s) :=
          div_le_div_of_nonneg_left zero_le_one
            (mul_pos (sq_pos_of_pos (by linarith only [hs.1])) (integE1_pos _ _ _ _ _ _))
            (mul_le_mul_of_nonneg_left hE_le (sq_nonneg s))
  have hcoeff_gt : (566 : ℝ) < 3 ^ 2 / (16 * (1 / 100) ^ 2 * Real.pi ^ 2) := by
    have hpi2 := pow_lt_pow_left₀ Real.pi_lt_d2 Real.pi_pos.le (by norm_num : 2 ≠ 0)
    rw [show (3 : ℝ) ^ 2 / (16 * (1 / 100) ^ 2 * Real.pi ^ 2) = 90000 / (16 * Real.pi ^ 2) by ring]
    have h1 : 90000 / (16 * 3.15 ^ 2) < 90000 / (16 * Real.pi ^ 2) :=
      div_lt_div_of_pos_left (by norm_num) (by positivity [Real.pi_pos]) (by linarith only [hpi2])
    linarith only [h1]
  have h1 := mul_lt_mul_of_pos_right hcoeff_gt (by norm_num : (0 : ℝ) < 9 / 10 * (99901 / 100000))
  have h2 := mul_le_mul_of_nonneg_left (mul_le_mul hI_ge hE_ξ_ge (by norm_num)
    (by linarith only [hI_ge])) (by positivity [Real.pi_pos] :
      (0 : ℝ) ≤ (3 : ℝ) ^ 2 / (16 * (1 / 100) ^ 2 * Real.pi ^ 2))
  have hP_nn := mul_nonneg (by norm_num : (0 : ℝ) ≤ (1 : ℝ) ^ 2 * 1)
    (integE1_pos (1 / 100) N₁ L₁ 1 u₁ 10).le
  rw [freeBoundaryZ_def, fluxQ_def, add_mul,
    show (3 : ℝ) ^ 2 * auxI (1 / 100) N₁ L₁ K₁ 1 10 u₁ / (16 * (1 / 100) ^ 2 * Real.pi ^ 2) *
        integE1 (1 / 100) N₁ L₁ 1 u₁ 10 =
      ((3 : ℝ) ^ 2 / (16 * (1 / 100) ^ 2 * Real.pi ^ 2)) *
        (auxI (1 / 100) N₁ L₁ K₁ 1 10 u₁ * integE1 (1 / 100) N₁ L₁ 1 u₁ 10) by ring]
  linarith only [hsolid_lb, h1, h2, hP_nn]

/-! ### Printed upper-envelope counterexample -/

/-- Counterexample to the printed upper free-boundary envelope: concrete positive parameters
satisfying all standing coefficient bounds (`N₁ = N₂ ≡ 1`, `L₁ = L₂ ≡ 10`, `K₁ ≡ 1`, `K₂ ≡ 0`,
`a = 1 / 100`, `α₀ = 1`, `ξ = 10`, `P^* = 1`, `k = 3`, `Ntilde₁ = 30`), for which `ε₂(α₀) < 1`,
`ξ ∈ (α₀, xiHatRep)`, and `upperBoundZ1Printed < freeBoundaryZ`. -/
theorem upperBoundZ1Printed_counterexample :
    (let a : ℝ := 1 / 100; let k : ℝ := 3; let Pstar : ℝ := 1; let K_M : ℝ := 1
    let L_M : ℝ := 10; let L_m : ℝ := 10; let N_M : ℝ := 1; let N_m : ℝ := 1; let Ntilde₁ : ℝ := 30
    let Ltilde₁ : ℝ := 1 / 100000; let Ktilde₁ : ℝ := 1 / 100000; let Ntilde₂ : ℝ := 1 / 100000
    let Ltilde₂ : ℝ := 1 / 100000; let Ktilde₂ : ℝ := 1 / 100000; let α₀ : ℝ := 1; let ξ : ℝ := 10
    let N₁ : ℝ → ℝ := fun _ ↦ 1; let N₂ : ℝ → ℝ := fun _ ↦ 1; let L₁ : ℝ → ℝ := fun _ ↦ 10
    let L₂ : ℝ → ℝ := fun _ ↦ 10; let K₁ : ℝ → ℝ := fun _ ↦ 1; let K₂ : ℝ → ℝ := fun _ ↦ 0
    epsilon2Rep a k K_M L_M L_m N_M N_m Ntilde₂ Ltilde₂ Ktilde₂ α₀ α₀ < 1 ∧
      ∃ hξ : ξ ∈ Set.Ioo α₀ (xiHatRep a k Pstar K_M L_M L_m N_M N_m
          Ntilde₁ Ltilde₁ Ktilde₁ Ntilde₂ Ltilde₂ Ktilde₂ α₀),
        ∃ hεξ : epsilon2Rep a k K_M L_M L_m N_M N_m Ntilde₂ Ltilde₂ Ktilde₂ α₀ ξ < 1,
          upperBoundZ1Printed a k Pstar K_M L_M L_m N_M α₀
              (xiHatRep a k Pstar K_M L_M L_m N_M N_m
                Ntilde₁ Ltilde₁ Ktilde₁ Ntilde₂ Ltilde₂ Ktilde₂ α₀) ξ <
            freeBoundaryZ a k Pstar N₁ N₂ L₁ L₂ K₁ K₂ α₀ ξ
              (liquidSol a k Pstar N₁ L₁ K₁ α₀ ξ)
              (solidSol (K_M := K_M) (L_M := L_M) (N_M := N_M) (Ntilde₂ := Ntilde₂)
                (Ltilde₂ := Ltilde₂) (Ktilde₂ := Ktilde₂) (N₂ := N₂) (L₂ := L₂) (K₂ := K₂)
                (by norm_num) (by norm_num) hξ.1.le (by norm_num) (by norm_num)
                (fun _ ↦ by norm_num) (fun _ ↦ by norm_num) (fun _ ↦ by norm_num)
                (fun _ _ ↦ by rw [sub_self, abs_zero]; positivity)
                (fun _ _ ↦ by rw [sub_self, abs_zero]; positivity)
                (fun _ _ ↦ by rw [sub_self, abs_zero]; positivity) hεξ)) := by
  intro a k Pstar K_M L_M L_m N_M N_m Ntilde₁ Ltilde₁ Ktilde₁ Ntilde₂ Ltilde₂ Ktilde₂ α₀ ξ
    N₁ N₂ L₁ L₂ K₁ K₂
  have h11_bar1 := lt_xiBar1Rep_of_lt_one (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    errata1_epsilon1_eleven_lt_one
  have hbar1_80 := xiBar1Rep_lt_of_one_lt (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    errata1_one_lt_epsilon1_eighty
  obtain ⟨hε2_0, h11_bar2⟩ := epsilon2Rep_alpha0_and_lt_xiBar2Rep (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) errata1_epsilon2_eleven_lt_one
  set xiHat := xiHatRep a k Pstar K_M L_M L_m N_M N_m
    Ntilde₁ Ltilde₁ Ktilde₁ Ntilde₂ Ltilde₂ Ktilde₂ α₀
  have h11_hat : 11 < xiHat := by
    dsimp only [xiHat]; rw [xiHatRep_def]; exact lt_min h11_bar1 h11_bar2
  have hhat_80 : xiHat < 80 := (xiHatRep_le_left _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).trans_lt hbar1_80
  have hξ : ξ ∈ Set.Ioo α₀ xiHat := ⟨by norm_num, by dsimp only [ξ]; linarith only [h11_hat]⟩
  have hεξ := epsilon2Rep_lt_one (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hε2_0 hξ.1.le (hξ.2.trans_le (xiHatRep_le_right _ _ _ _ _ _ _ _ _ _ _ _ _ _ _))
  refine ⟨hε2_0, hξ, hεξ, (errata1_upperBoundZ1Printed_lt (by linarith only [h11_hat])
    hhat_80).trans ((by norm_num : (198 : ℝ) ≤ 392).trans_lt (errata1_freeBoundaryZ_gt
      (solidSol_continuous _ _ _ _ _ _ _ _ _ _ _ _).continuousOn))⟩

/-! ### Printed lower-envelope and lower-endpoint counterexamples -/

/-- Counterexample to the printed lower free-boundary envelope: concrete positive parameters
satisfying all standing coefficient bounds (`N₁ = N₂ ≡ 1`, `L₁ = L₂ ≡ 1`, `K₁ ≡ 1`, `K₂ ≡ 0`,
`a = 1`, `α₀ = 1 / 2`, `ξ = 1`, `P^* = 10`, `k = 0`), for which `ε₂(α₀) < 1`,
`ξ ∈ (α₀, xiHatRep)`, and `freeBoundaryZ < lowerBoundZ2Printed`. -/
theorem lowerBoundZ2Printed_counterexample :
    (let a : ℝ := 1; let k : ℝ := 0; let Pstar : ℝ := 10; let K_M : ℝ := 1; let L_M : ℝ := 1
    let L_m : ℝ := 1; let N_M : ℝ := 1; let N_m : ℝ := 1; let Ntilde₁ : ℝ := 1 / 1000
    let Ltilde₁ : ℝ := 1 / 1000; let Ktilde₁ : ℝ := 1 / 1000; let Ntilde₂ : ℝ := 1 / 1000
    let Ltilde₂ : ℝ := 1 / 1000; let Ktilde₂ : ℝ := 1 / 1000; let α₀ : ℝ := 1 / 2; let ξ : ℝ := 1
    let N₁ : ℝ → ℝ := fun _ ↦ 1; let N₂ : ℝ → ℝ := fun _ ↦ 1; let L₁ : ℝ → ℝ := fun _ ↦ 1
    let L₂ : ℝ → ℝ := fun _ ↦ 1; let K₁ : ℝ → ℝ := fun _ ↦ 1; let K₂ : ℝ → ℝ := fun _ ↦ 0
    epsilon2Rep a k K_M L_M L_m N_M N_m Ntilde₂ Ltilde₂ Ktilde₂ α₀ α₀ < 1 ∧
      ∃ hξ : ξ ∈ Set.Ioo α₀ (xiHatRep a k Pstar K_M L_M L_m N_M N_m
          Ntilde₁ Ltilde₁ Ktilde₁ Ntilde₂ Ltilde₂ Ktilde₂ α₀),
        ∃ hεξ : epsilon2Rep a k K_M L_M L_m N_M N_m Ntilde₂ Ltilde₂ Ktilde₂ α₀ ξ < 1,
          freeBoundaryZ a k Pstar N₁ N₂ L₁ L₂ K₁ K₂ α₀ ξ
              (liquidSol a k Pstar N₁ L₁ K₁ α₀ ξ)
              (solidSol (K_M := K_M) (L_M := L_M) (N_M := N_M) (Ntilde₂ := Ntilde₂)
                (Ltilde₂ := Ltilde₂) (Ktilde₂ := Ktilde₂) (N₂ := N₂) (L₂ := L₂) (K₂ := K₂)
                (by norm_num) (by norm_num) hξ.1.le (by norm_num) (by norm_num)
                (fun _ ↦ by norm_num) (fun _ ↦ by norm_num) (fun _ ↦ by norm_num)
                (fun _ _ ↦ by rw [sub_self, abs_zero]; positivity)
                (fun _ _ ↦ by rw [sub_self, abs_zero]; positivity)
                (fun _ _ ↦ by rw [sub_self, abs_zero]; positivity) hεξ) <
            lowerBoundZ2Printed a Pstar L_M L_m N_M α₀ ξ) := by
  intro a k Pstar K_M L_M L_m N_M N_m Ntilde₁ Ltilde₁ Ktilde₁ Ntilde₂ Ltilde₂ Ktilde₂ α₀ ξ
    N₁ N₂ L₁ L₂ K₁ K₂
  have hε1 : epsilon1Rep a k Pstar N_M L_m K_M Ntilde₁ Ltilde₁ Ktilde₁ α₀ (3 / 2) < 1 := by
    rw [epsilon1Rep_def, tildeChi1_def, tildePhi1Rep_def]
    dsimp only [a, k, Pstar, N_M, L_m, K_M, Ntilde₁, Ltilde₁, Ktilde₁, α₀]; norm_num
  have hε2 : epsilon2Rep a k K_M L_M L_m N_M N_m Ntilde₂ Ltilde₂ Ktilde₂ α₀ (3 / 2) < 1 := by
    refine epsilon2Rep_k0_lt_one (by norm_num) (by norm_num) ?_ (by
      dsimp only [L_M, L_m, N_m, Ntilde₂, N_M, Ltilde₂]; norm_num)
    have hg2_lt : gaussianRatio (a * (3 / 2) * √(N_M / L_m)) < 6 / 7 := by
      rw [show a * (3 / 2) * √(N_M / L_m) = 3 / 2 by dsimp only [a, N_M, L_m]; norm_num]
      have hsw := gaussianRatio_lt_szarekWerner (by norm_num : (0 : ℝ) < 3 / 2)
      rw [show √((3 / 2 : ℝ) ^ 2 + 4) = 5 / 2 by
        rw [show (3 / 2 : ℝ) ^ 2 + 4 = (5 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at hsw
      exact hsw.trans_eq (by norm_num)
    dsimp only [L_M, L_m, N_m, Ntilde₂, N_M, Ltilde₂]; linarith only [hg2_lt]
  have hbar1 := lt_xiBar1Rep_of_lt_one (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hε1
  obtain ⟨hε2_0, hbar2⟩ := epsilon2Rep_alpha0_and_lt_xiBar2Rep (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hε2
  have hξ : ξ ∈ Set.Ioo α₀ (xiHatRep a k Pstar K_M L_M L_m N_M N_m
      Ntilde₁ Ltilde₁ Ktilde₁ Ntilde₂ Ltilde₂ Ktilde₂ α₀) := by
    rw [xiHatRep_def]; exact ⟨by norm_num, (by norm_num : ξ < 3 / 2).trans (lt_min hbar1 hbar2)⟩
  have hεξ : epsilon2Rep a k K_M L_M L_m N_M N_m Ntilde₂ Ltilde₂ Ktilde₂ α₀ ξ < 1 :=
    epsilon2Rep_lt_one (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hε2_0 hξ.1.le (hξ.2.trans_le (xiHatRep_le_right _ _ _ _ _ _ _ _ _ _ _ _ _ _ _))
  refine ⟨hε2_0, hξ, hεξ, ?_⟩
  set u₁ := liquidSol a k Pstar N₁ L₁ K₁ α₀ ξ
  set u₂ := solidSol (K_M := K_M) (L_M := L_M) (N_M := N_M) (Ntilde₂ := Ntilde₂)
    (Ltilde₂ := Ltilde₂) (Ktilde₂ := Ktilde₂) (N₂ := N₂) (L₂ := L₂) (K₂ := K₂)
    (by norm_num) (by norm_num) hξ.1.le (by norm_num) (by norm_num)
    (fun _ ↦ by norm_num) (fun _ ↦ by norm_num) (fun _ ↦ by norm_num)
    (fun _ _ ↦ by rw [sub_self, abs_zero]; positivity)
    (fun _ _ ↦ by rw [sub_self, abs_zero]; positivity)
    (fun _ _ ↦ by rw [sub_self, abs_zero]; positivity) hεξ
  have hcont2 : ContinuousOn u₂ (Set.Ici ξ) :=
    (solidSol_continuous _ _ _ _ _ _ _ _ _ _ _ _).continuousOn
  have hchi_pos := chi2Inf_pos (a := a) (N₂ := N₂) (L₂ := L₂) (L_m := L_m) (by norm_num)
    (by norm_num) (fun _ ↦ by dsimp only [L₂, L_m]; norm_num) (fun _ ↦ by dsimp only [N₂]; norm_num)
    hcont2 continuous_const continuous_const
  have hchi_le := chi2Inf_le (a := a) (N_m := N_m) (L_m := L_m) (L_M := L_M) (N₂ := N₂)
    (L₂ := L₂) (ξ := ξ) (u₂ := u₂) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun _ ↦ by dsimp only [L₂, L_m, L_M]; norm_num) (fun _ ↦ by dsimp only [N₂, N_m]; norm_num)
    hcont2 continuous_const continuous_const
  rw [show (1 - gaussianRatio (a * ξ * √(N_m / L_M))) / (L_m * ξ) =
      (1 - gaussianRatio (a * ξ * √(N_M / L_m))) / (L_M * ξ) from rfl] at hchi_le
  have hsolid_le : (-1 + phi2Inf a k N₂ L₂ K₂ ξ u₂) / chi2Inf a N₂ L₂ ξ u₂ ≤
      -(L_M * ξ / (1 - gaussianRatio (a * ξ * √(N_M / L_m)))) := by
    have hinv := (inv_div (1 - gaussianRatio (a * ξ * √(N_M / L_m))) (L_M * ξ)).symm.trans_le
      (inv_anti₀ hchi_pos hchi_le)
    rw [phi2Inf_const_zero, add_zero]
    linarith only [hinv, show (-1 : ℝ) / chi2Inf a N₂ L₂ ξ u₂ = -(chi2Inf a N₂ L₂ ξ u₂)⁻¹ by ring]
  have hE_le := integE1_const_le_one (a := a) (cN := 1) (cL := 1) (by norm_num) (by norm_num)
    (by dsimp only [α₀]; norm_num) hξ.1.le u₁
  have hQ_eq : fluxQ a k Pstar N₁ L₁ K₁ α₀ ξ u₁ = 5 / 2 := by
    rw [fluxQ_def]; dsimp only [k, α₀, Pstar]; norm_num
  have hliq_le : fluxQ a k Pstar N₁ L₁ K₁ α₀ ξ u₁ * integE1 a N₁ L₁ α₀ u₁ ξ ≤ 5 / 2 := by
    rw [hQ_eq]; linarith only [hE_le]
  have hexp_ge : 1 ≤ Real.exp (a ^ 2 * (N_M / L_m) * (ξ ^ 2 - α₀ ^ 2)) := by
    rw [Real.one_le_exp_iff]; dsimp only [a, N_M, L_m, ξ, α₀]; norm_num
  have hlb_gt : 5 - L_M * ξ / (1 - gaussianRatio (a * ξ * √(N_M / L_m))) ≤
      lowerBoundZ2Printed a Pstar L_M L_m N_M α₀ ξ := by
    rw [lowerBoundZ2Printed_def]; have hαP : α₀ * Pstar = 5 := by dsimp only [α₀, Pstar]; norm_num
    linarith only [hexp_ge, hαP]
  rw [freeBoundaryZ_def]; linarith only [hsolid_le, hliq_le, hlb_gt]

/-- Counterexample refuting free-boundary existence under the printed lower-endpoint condition
`M α₀^3 ≤ \mathcal{Z}_2^{\mathrm{printed}}(α₀)`: for `a = 1 / 20`, `α₀ = 1 / 2`, `P^* = 10`,
`k = 0`, `L_m = L_M = 1`, `N_m = N_M = 1`, `K_M = 1`, `K₁ ≡ 1`, `K₂ ≡ 0`, and
`M = (Z₂^{\mathrm{printed}}(α₀) + Z₂^{\mathrm{rep}}(α₀)) / (2 α₀^3)`, we have `ε₂(α₀) < 1`,
`0 < M`, `M α₀^3 < Z₂^{\mathrm{printed}}(α₀)`, `Z₁^{\mathrm{printed}}(\hat{ξ}) ≤ M \hat{ξ}^3`,
yet `freeBoundaryZ < M ξ^3` for all `ξ > α₀` and any continuous `(u₁, u₂)`. -/
theorem cotaZ2Printed_counterexample :
    (let a : ℝ := 1 / 20; let k : ℝ := 0; let Pstar : ℝ := 10; let K_M : ℝ := 1; let L_M : ℝ := 1
    let L_m : ℝ := 1; let N_M : ℝ := 1; let N_m : ℝ := 1; let Ntilde₁ : ℝ := 1 / 1000
    let Ltilde₁ : ℝ := 1 / 1000; let Ktilde₁ : ℝ := 1 / 1000; let Ntilde₂ : ℝ := 1 / 1000
    let Ltilde₂ : ℝ := 1 / 1000; let Ktilde₂ : ℝ := 1 / 1000; let α₀ : ℝ := 1 / 2
    let N₁ : ℝ → ℝ := fun _ ↦ 1; let N₂ : ℝ → ℝ := fun _ ↦ 1; let L₁ : ℝ → ℝ := fun _ ↦ 1
    let L₂ : ℝ → ℝ := fun _ ↦ 1; let K₁ : ℝ → ℝ := fun _ ↦ 1; let K₂ : ℝ → ℝ := fun _ ↦ 0
    let M : ℝ := (lowerBoundZ2Printed a Pstar L_M L_m N_M α₀ α₀ +
        lowerBoundZ2Rep a Pstar L_M L_m N_M α₀ α₀) / (2 * α₀ ^ 3)
    let xiHat := xiHatRep a k Pstar K_M L_M L_m N_M N_m
      Ntilde₁ Ltilde₁ Ktilde₁ Ntilde₂ Ltilde₂ Ktilde₂ α₀
    epsilon2Rep a k K_M L_M L_m N_M N_m Ntilde₂ Ltilde₂ Ktilde₂ α₀ α₀ < 1 ∧
      0 < M ∧
      M * α₀ ^ 3 < lowerBoundZ2Printed a Pstar L_M L_m N_M α₀ α₀ ∧
      upperBoundZ1Printed a k Pstar K_M L_M L_m N_M α₀ xiHat xiHat ≤ M * xiHat ^ 3 ∧
      ∀ ξ > α₀, ∀ u₁ u₂ : ℝ → ℝ,
        ContinuousOn u₁ (Set.Icc α₀ ξ) → ContinuousOn u₂ (Set.Ici ξ) →
          freeBoundaryZ a k Pstar N₁ N₂ L₁ L₂ K₁ K₂ α₀ ξ u₁ u₂ < M * ξ ^ 3) := by
  intro a k Pstar K_M L_M L_m N_M N_m Ntilde₁ Ltilde₁ Ktilde₁ Ntilde₂ Ltilde₂ Ktilde₂ α₀
    N₁ N₂ L₁ L₂ K₁ K₂ M xiHat
  have harg_eq : a * α₀ * √(N_M / L_m) = 1 / 40 := by dsimp only [a, α₀, N_M, L_m]; norm_num
  have hg_le : gaussianRatio (a * α₀ * √(N_M / L_m)) ≤ 1 / 20 :=
    (gaussianRatio_le_two_mul (by dsimp only [a, α₀, N_M, L_m]; positivity)).trans
      (by rw [harg_eq]; norm_num)
  have hden_ge : 19 / 20 ≤ 1 - gaussianRatio (a * α₀ * √(N_M / L_m)) := by linarith only [hg_le]
  have hquot_le : L_M * α₀ / (1 - gaussianRatio (a * α₀ * √(N_M / L_m))) ≤ 10 / 19 := by
    dsimp only [L_M, α₀]
    exact (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hden_ge).trans (by norm_num)
  have hε0 : epsilon2Rep a k K_M L_M L_m N_M N_m Ntilde₂ Ltilde₂ Ktilde₂ α₀ α₀ < 1 := by
    refine epsilon2Rep_k0_lt_one (by norm_num) (by norm_num) ?_ (by
      dsimp only [L_M, L_m, N_m, Ntilde₂, N_M, Ltilde₂]; norm_num)
    dsimp only [L_M, L_m, N_m, Ntilde₂, N_M, Ltilde₂]; linarith only [hden_ge]
  have hZ2_pr : lowerBoundZ2Printed a Pstar L_M L_m N_M α₀ α₀ =
      5 - L_M * α₀ / (1 - gaussianRatio (a * α₀ * √(N_M / L_m))) := by
    rw [lowerBoundZ2Printed_def, show a ^ 2 * (N_M / L_m) * (α₀ ^ 2 - α₀ ^ 2) = 0 by ring,
      Real.exp_zero, mul_one]; dsimp only [α₀, Pstar]; norm_num
  have hZ2_rep : lowerBoundZ2Rep a Pstar L_M L_m N_M α₀ α₀ =
      5 / 2 - L_M * α₀ / (1 - gaussianRatio (a * α₀ * √(N_M / L_m))) := by
    rw [lowerBoundZ2Rep_self]; dsimp only [α₀, Pstar]; norm_num
  have hMα : M * α₀ ^ 3 = (lowerBoundZ2Printed a Pstar L_M L_m N_M α₀ α₀ +
      lowerBoundZ2Rep a Pstar L_M L_m N_M α₀ α₀) / 2 := by
    dsimp only [M]; field_simp [show α₀ ≠ 0 by dsimp only [α₀]; norm_num]
  have hMα_ge : (5 / 2 : ℝ) < M * α₀ ^ 3 := by rw [hMα, hZ2_pr, hZ2_rep]; linarith only [hquot_le]
  have hM_pos : 0 < M := by
    nlinarith only [hMα_ge, show (0 : ℝ) < α₀ ^ 3 by dsimp only [α₀]; norm_num]
  have hMα_lt : M * α₀ ^ 3 < lowerBoundZ2Printed a Pstar L_M L_m N_M α₀ α₀ := by
    rw [hMα, hZ2_pr, hZ2_rep]; linarith only
  have hhat_gt : α₀ < xiHat := xiHatRep_gt (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hε0
  have hZ1_le : upperBoundZ1Printed a k Pstar K_M L_M L_m N_M α₀ xiHat xiHat ≤ M * xiHat ^ 3 := by
    rw [upperBoundZ1Printed_def, show K_M * k ^ 2 / (16 * a ^ 2 * Real.pi ^ 2 * L_m) *
        (1 / α₀ + L_M / (xiHat * (1 - gaussianRatio (a * xiHat * √(N_M / L_m))))) = 0 by
      dsimp only [k]; simp]
    rw [add_zero, show α₀ ^ 2 * Pstar = 5 / 2 by dsimp only [α₀, Pstar]; norm_num]
    exact (hMα_ge.trans (mul_lt_mul_of_pos_left
      (pow_lt_pow_left₀ hhat_gt (by dsimp only [α₀]; norm_num) (by norm_num : 3 ≠ 0)) hM_pos)).le
  refine ⟨hε0, hM_pos, hMα_lt, hZ1_le, fun ξ hξ u₁ u₂ hu₁ hu₂ ↦ ?_⟩
  have hξ_pos : 0 < ξ := (by dsimp only [α₀]; norm_num : (0 : ℝ) < α₀).trans hξ
  have hchi_pos := chi2Inf_pos (a := a) (N₂ := N₂) (L₂ := L₂) (L_m := L_m) hξ_pos (by norm_num)
    (fun _ ↦ by dsimp only [L₂, L_m]; norm_num) (fun _ ↦ by dsimp only [N₂]; norm_num)
    hu₂ continuous_const continuous_const
  have hsolid_neg : (-1 + phi2Inf a k N₂ L₂ K₂ ξ u₂) / chi2Inf a N₂ L₂ ξ u₂ < 0 := by
    rw [phi2Inf_const_zero, add_zero]; exact div_neg_of_neg_of_pos (by norm_num) hchi_pos
  have hE_le := integE1_const_le_one (a := a) (cN := 1) (cL := 1) (by norm_num) (by norm_num)
    (by dsimp only [α₀]; norm_num) hξ.le u₁
  have hQ_eq : fluxQ a k Pstar N₁ L₁ K₁ α₀ ξ u₁ = 5 / 2 := by
    rw [fluxQ_def]; dsimp only [k, α₀, Pstar]; norm_num
  have hcube := mul_lt_mul_of_pos_left
    (pow_lt_pow_left₀ hξ (by dsimp only [α₀]; norm_num) (by norm_num : 3 ≠ 0)) hM_pos
  rw [freeBoundaryZ_def, hQ_eq]
  exact (by linarith only [hsolid_neg, hE_le] :
    (-1 + phi2Inf a k N₂ L₂ K₂ ξ u₂) / chi2Inf a N₂ L₂ ξ u₂ +
      5 / 2 * integE1 a N₁ L₁ α₀ u₁ ξ < 5 / 2).trans (hMα_ge.trans hcube)

/-! ### Non-strict lower-endpoint sharpness counterexample helpers -/

private lemma errata3_one_fiftieth_le : (1 / 50 : ℝ) / (16 * Real.pi ^ 2) ≤ 1 / 7200 :=
  (div_le_div_of_nonneg_left (by norm_num) (by norm_num) sixteen_pi_sq_ge).trans (by norm_num)

private lemma errata3_epsilon1_two_lt_one :
    epsilon1Rep 1 1 (1 + 1 / (1 - gaussianRatio 1)) 1 1 1 (1 / 100) (1 / 100) (1 / 100) 1 2 <
      1 := by
  obtain ⟨_, hinv_g1⟩ := one_sub_gaussianRatio_one_bounds
  rw [epsilon1Rep_def, tildeChi1_def, tildePhi1Rep_def,
    show (1 : ℝ) ^ 2 * (1 / 1) * (2 ^ 2 - 1 ^ 2 : ℝ) = 3 by norm_num]
  have hchi_eq : tildeChi1 1 1 1 (1 / 100) (1 / 100) 1 2 = 3 / 200 := by
    rw [tildeChi1_def]; norm_num
  have hchi_bd : 2 * (1 : ℝ) ^ 2 * (1 + 1 / (1 - gaussianRatio 1)) *
      (((1 : ℝ) ^ 2 / 1) * (1 / 100 / 1 + 1 * (1 / 100) / 1 ^ 2) * (2 + 1 ^ 2 / 2 - 2 * 1) +
        (1 / 100 / 1 ^ 2) * (1 / 1 - 1 / 2)) < 4 / 25 := by
    rw [← tildeChi1_def, hchi_eq]; linarith only [hinv_g1]
  have hc_le : ((1 : ℝ) ^ 2 / (16 * 1 ^ 2 * Real.pi ^ 2)) * (1 / 1) * 1 ^ 2 *
      (1 / 100 / 1 + 1 * (1 / 100) / 1 ^ 2) ≤ 1 / 7200 :=
    (by ring : ((1 : ℝ) ^ 2 / (16 * 1 ^ 2 * Real.pi ^ 2)) * (1 / 1) * 1 ^ 2 *
        (1 / 100 / 1 + 1 * (1 / 100) / 1 ^ 2) = (1 / 50 : ℝ) / (16 * Real.pi ^ 2)) ▸
      errata3_one_fiftieth_le
  have hc2_le : ((1 : ℝ) ^ 2 / (16 * 1 ^ 2 * Real.pi ^ 2)) *
      (1 * (1 / 100) / 1 ^ 2 + (1 / 100) / 1) ≤ 1 / 7200 :=
    (by ring : ((1 : ℝ) ^ 2 / (16 * 1 ^ 2 * Real.pi ^ 2)) *
        (1 * (1 / 100) / 1 ^ 2 + (1 / 100) / 1) = (1 / 50 : ℝ) / (16 * Real.pi ^ 2)) ▸
      errata3_one_fiftieth_le
  have hE_pos := Real.exp_pos (3 : ℝ)
  have hE_lt : Real.exp 3 < 27 := by
    rw [show Real.exp 3 = Real.exp 1 ^ 3 by rw [← Real.exp_nat_mul 1 3]; norm_num]
    exact (pow_lt_pow_left₀ Real.exp_one_lt_three (Real.exp_pos 1).le (by norm_num)).trans_eq
      (by norm_num)
  have hE_sq : Real.exp 3 ^ 2 < 729 := by nlinarith only [hE_pos, hE_lt]
  have hlog2_lt : Real.log 2 < 7 / 10 := by linarith only [Real.log_two_lt_d9]
  have hlog2_gt : (69 / 100 : ℝ) < Real.log 2 := by linarith only [Real.log_two_gt_d9]
  have hlog_half := Real.log_nonpos (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 : ℝ) / 2 ≤ 1)
  have hp1 := mul_le_mul (mul_le_mul hc_le hE_lt.le hE_pos.le (by norm_num))
    (by linarith only [hlog_half] :
      Real.log ((1 : ℝ) / 2) + 2 / 1 + 1 / 2 - 1 ^ 2 / (2 * 2 ^ 2) - 3 / 2 ≤ 1)
    (by rw [one_div, Real.log_inv]; linarith only [hlog2_lt]) (by norm_num)
  have hp2 : ((1 : ℝ) ^ 2 / (16 * 1 ^ 2 * Real.pi ^ 2)) *
      (1 * (1 / 100) / 1 ^ 2 + (1 / 100) / 1) * Real.exp 3 *
      (1 / (2 * (1 : ℝ) ^ 2) + 1 / (2 * 2 ^ 2) - 1 / (1 * 2)) ≤ 1 / 100 := by
    rw [show 1 / (2 * (1 : ℝ) ^ 2) + 1 / (2 * 2 ^ 2) - 1 / (1 * 2) = 1 / 8 by norm_num]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul hc2_le hE_lt.le hE_pos.le (by norm_num))
      (by norm_num)).trans (by norm_num)
  have hp3 := mul_le_mul (mul_le_mul hc_le hE_sq.le (sq_nonneg _) (by norm_num))
    (by rw [div_one]; linarith only [hlog2_lt] :
      Real.log ((2 : ℝ) / 1) - 1 ^ 2 / (2 * 2 ^ 2) - 3 / 2 + 2 * 1 / 2 ≤ 1)
    (by rw [div_one]; linarith only [hlog2_gt]) (by norm_num)
  linarith only [hchi_bd, hp1, hp2, hp3]

private lemma errata3_one_lt_epsilon1_three :
    1 < epsilon1Rep 1 1 (1 + 1 / (1 - gaussianRatio 1)) 1 1 1 (1 / 100) (1 / 100) (1 / 100) 1 3 :=
  by
  rw [epsilon1Rep_def]
  have hchi_term_nn : 0 ≤ 2 * (1 : ℝ) ^ 2 * (1 + 1 / (1 - gaussianRatio 1)) *
      tildeChi1 1 1 1 (1 / 100) (1 / 100) 1 3 := by
    have ht := tildeChi1_nonneg (a := (1 : ℝ)) (N_M := 1) (L_m := 1) (Ntilde₁ := 1 / 100)
      (Ltilde₁ := 1 / 100) (α₀ := 1) (η := 3) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
    have hg := one_sub_gaussianRatio_pos 1; positivity
  rw [tildePhi1Rep_def, show (1 : ℝ) ^ 2 * (1 / 1) * (3 ^ 2 - 1 ^ 2 : ℝ) = 8 by norm_num]
  have ht1 : 0 ≤ Real.log ((1 : ℝ) / 3) + 3 / 1 + 1 / 3 - 1 ^ 2 / (2 * 3 ^ 2) - 3 / 2 := by
    rw [one_div, Real.log_inv]; linarith only [Real.log_three_lt_d9]
  have hp1_nn : 0 ≤ ((1 : ℝ) ^ 2 / (16 * 1 ^ 2 * Real.pi ^ 2)) * (1 / 1) * 1 ^ 2 *
      (1 / 100 / 1 + 1 * (1 / 100) / 1 ^ 2) * Real.exp 8 *
      (Real.log ((1 : ℝ) / 3) + 3 / 1 + 1 / 3 - 1 ^ 2 / (2 * 3 ^ 2) - 3 / 2) := by
    positivity [Real.pi_pos]
  have ht2 : (0 : ℝ) ≤ 1 / (2 * 1 ^ 2) + 1 / (2 * 3 ^ 2) - 1 / (1 * 3) := by norm_num
  have hp2_nn : 0 ≤ ((1 : ℝ) ^ 2 / (16 * 1 ^ 2 * Real.pi ^ 2)) *
      (1 * (1 / 100) / 1 ^ 2 + (1 / 100) / 1) * Real.exp 8 *
      (1 / (2 * (1 : ℝ) ^ 2) + 1 / (2 * 3 ^ 2) - 1 / (1 * 3)) := by positivity [Real.pi_pos]
  have he2 : (6 : ℝ) < Real.exp 2 := by
    have h1 : (5 / 2 : ℝ) < Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
    rw [show Real.exp 2 = Real.exp 1 ^ 2 by rw [← Real.exp_nat_mul 1 2]; norm_num]
    exact (by norm_num : (6 : ℝ) < (5 / 2) ^ 2).trans
      (pow_lt_pow_left₀ h1 (by norm_num) (by norm_num))
  have he16 : (6 : ℝ) ^ 8 < Real.exp 8 ^ 2 := by
    rw [show Real.exp 8 ^ 2 = Real.exp 2 ^ 8 by
      rw [← Real.exp_nat_mul 2 8, ← Real.exp_nat_mul 8 2]; congr 1; norm_num]
    exact pow_lt_pow_left₀ he2 (by norm_num) (by norm_num)
  have hc1_gt : (1 / 12800 : ℝ) < ((1 : ℝ) ^ 2 / (16 * 1 ^ 2 * Real.pi ^ 2)) * (1 / 1) * 1 ^ 2 *
      (1 / 100 / 1 + 1 * (1 / 100) / 1 ^ 2) := by
    have hpi2 : Real.pi ^ 2 < 16 := by nlinarith only [Real.pi_lt_four, Real.pi_pos]
    rw [show ((1 : ℝ) ^ 2 / (16 * 1 ^ 2 * Real.pi ^ 2)) * (1 / 1) * 1 ^ 2 *
        (1 / 100 / 1 + 1 * (1 / 100) / 1 ^ 2) = (1 / 50 : ℝ) / (16 * Real.pi ^ 2) by ring]
    have hdiv : (1 / 50 : ℝ) / (16 * 16) < (1 / 50 : ℝ) / (16 * Real.pi ^ 2) :=
      div_lt_div_of_pos_left (by norm_num) (by positivity [Real.pi_pos]) (by linarith only [hpi2])
    linarith only [hdiv]
  have hlog3 : 1 < Real.log (3 / 1 : ℝ) := by
    rw [div_one, Real.lt_log_iff_exp_lt (by norm_num)]; exact Real.exp_one_lt_three
  have h2 := mul_lt_mul'' (mul_lt_mul'' hc1_gt he16 (by norm_num) (by norm_num))
    (by linarith only [hlog3] :
      (1 / 9 : ℝ) < Real.log ((3 : ℝ) / 1) - 1 ^ 2 / (2 * 3 ^ 2) - 3 / 2 + 2 * 1 / 3)
    (by norm_num) (by norm_num)
  linarith only [hchi_term_nn, hp1_nn, hp2_nn, h2]

private lemma errata3_epsilon2_two_lt_one :
    epsilon2Rep 1 1 1 1 1 1 1 (1 / 100) (1 / 100) (1 / 100) 1 2 < 1 := by
  rw [epsilon2Rep_def, tildePhi2Rep_def]
  have htp2 : 2 * (((1 : ℝ) ^ 2 / (16 * 1 ^ 2 * Real.pi ^ 2)) *
      (1 * (1 / 100) / 1 ^ 2 + 1 * 1 * (1 * (1 / 100) + 1 * (1 / 100)) / (1 * 1 ^ 3) +
        (1 / 100) / 1) / (2 * 1 ^ 2)) ≤ 1 / 100 := by
    rw [show 2 * (((1 : ℝ) ^ 2 / (16 * 1 ^ 2 * Real.pi ^ 2)) *
        (1 * (1 / 100) / 1 ^ 2 + 1 * 1 * (1 * (1 / 100) + 1 * (1 / 100)) / (1 * 1 ^ 3) +
          (1 / 100) / 1) / (2 * 1 ^ 2)) = 2 * ((1 / 50 : ℝ) / (16 * Real.pi ^ 2)) by ring]
    linarith only [errata3_one_fiftieth_le]
  have hg1_le : gaussianRatio ((1 : ℝ) * 2 * √(1 / 1)) ≤ 1 := (gaussianRatio_lt_one _).le
  have hg2_lt : gaussianRatio ((1 : ℝ) * 2 * √(1 / 1)) < 10 / 11 := by
    rw [show (1 : ℝ) * 2 * √(1 / 1) = 2 by norm_num]
    have hsw := gaussianRatio_lt_szarekWerner two_pos
    have hsqrt8 : (28 / 10 : ℝ) < √(2 ^ 2 + 4) := Real.lt_sqrt_of_sq_lt (by norm_num)
    rw [show 4 * (2 : ℝ) = 8 by norm_num, show (3 : ℝ) * 2 = 6 by norm_num] at hsw
    have hdiv : (8 : ℝ) / (6 + √(2 ^ 2 + 4)) < 8 / (6 + 28 / 10) :=
      div_lt_div_of_pos_left (by norm_num) (by norm_num) (by linarith only [hsqrt8])
    exact hsw.trans (hdiv.trans_eq (by norm_num))
  have hnum_le : 2 * (1 : ℝ) * (gaussianRatio (1 * 2 * √(1 / 1)) * (1 ^ 2 / (2 * 1 ^ 2 * 1)) *
      (1 * (1 / 100) + 1 * (1 / 100)) + 1 / 100) ≤ 1 / 25 := by linarith only [hg1_le]
  have hden_gt : (1 / 11 : ℝ) < 1 ^ 2 * (1 - gaussianRatio (1 * 2 * √(1 / 1))) := by
    linarith only [hg2_lt]
  have hdiv_le := (div_le_div₀ (by norm_num : (0 : ℝ) ≤ 1 / 25) hnum_le (by norm_num)
    hden_gt.le).trans (by norm_num : (1 / 25 : ℝ) / (1 / 11) ≤ 11 / 25)
  have hfac_le : 1 + (1 : ℝ) ^ 2 * 1 / (16 * 1 ^ 2 * Real.pi ^ 2 * 1) * (1 / 1 ^ 2) ≤
      145 / 144 := by
    rw [show (1 : ℝ) ^ 2 * 1 / (16 * 1 ^ 2 * Real.pi ^ 2 * 1) * (1 / 1 ^ 2) =
        1 / (16 * Real.pi ^ 2) by ring]
    linarith only [(div_le_div_of_nonneg_left zero_le_one (by norm_num) sixteen_pi_sq_ge).trans
      (by norm_num : (1 : ℝ) / 144 ≤ 1 / 144)]
  linarith only [htp2, mul_le_mul hdiv_le hfac_le (by positivity [Real.pi_pos]) (by norm_num)]

private lemma errata3_upperBoundZ1Rep_le {xiHat : ℝ} (h2_hat : 2 < xiHat) (hhat_3 : xiHat < 3) :
    upperBoundZ1Rep 1 1 (1 + 1 / (1 - gaussianRatio 1)) 1 1 1 1 1 xiHat xiHat ≤
      1 * xiHat ^ 3 := by
  obtain ⟨_, hinv_g1⟩ := one_sub_gaussianRatio_one_bounds
  rw [upperBoundZ1Rep_def]
  have hg3 : gaussianRatio ((1 : ℝ) * xiHat * √(1 / 1)) < 20 / 21 := by
    rw [show (1 : ℝ) * xiHat * √(1 / 1) = xiHat by norm_num]
    have hsw := gaussianRatio_lt_szarekWerner (by norm_num : (0 : ℝ) < 3)
    have hsqrt13 : (36 / 10 : ℝ) < √(3 ^ 2 + 4) := Real.lt_sqrt_of_sq_lt (by norm_num)
    rw [show 4 * (3 : ℝ) = 12 by norm_num, show (3 : ℝ) * 3 = 9 by norm_num] at hsw
    have hdiv : (12 : ℝ) / (9 + √(3 ^ 2 + 4)) < 12 / (9 + 36 / 10) :=
      div_lt_div_of_pos_left (by norm_num) (by norm_num) (by linarith only [hsqrt13])
    exact (strictMono_gaussianRatio hhat_3).trans (hsw.trans (hdiv.trans_eq (by norm_num)))
  have hden_gt : (2 / 21 : ℝ) < 1 * xiHat * (1 - gaussianRatio ((1 : ℝ) * xiHat * √(1 / 1))) := by
    nlinarith only [h2_hat, hg3]
  have hfrac_lt : (1 : ℝ) / (1 * xiHat * (1 - gaussianRatio (1 * xiHat * √(1 / 1)))) < 21 / 2 :=
    (div_lt_div_of_pos_left zero_lt_one (by norm_num) hden_gt).trans_eq (by norm_num)
  have hcoeff_le : (1 : ℝ) ^ 2 * 1 / (16 * 1 ^ 2 * Real.pi ^ 2) ≤ 1 / 144 := by
    rw [show (1 : ℝ) ^ 2 * 1 / (16 * 1 ^ 2 * Real.pi ^ 2) = 1 / (16 * Real.pi ^ 2) by ring]
    exact (div_le_div_of_nonneg_left zero_le_one (by norm_num) sixteen_pi_sq_ge).trans (by norm_num)
  have hadd_nn : 0 ≤ (1 : ℝ) / 1 +
      1 / (1 * xiHat * (1 - gaussianRatio (1 * xiHat * √(1 / 1)))) := by
    have hp := div_pos zero_lt_one (by linarith only [hden_gt] :
      0 < 1 * xiHat * (1 - gaussianRatio (1 * xiHat * √(1 / 1))))
    linarith only [hp]
  have hterm2_le := mul_le_mul hcoeff_le (by linarith only [hfrac_lt] :
    (1 : ℝ) / 1 + 1 / (1 * xiHat * (1 - gaussianRatio (1 * xiHat * √(1 / 1)))) ≤ 1 + 21 / 2)
    hadd_nn (by norm_num)
  have hcube : (8 : ℝ) < 1 * xiHat ^ 3 := by
    have hpow := pow_lt_pow_left₀ h2_hat (by norm_num) (by norm_num : 3 ≠ 0); linarith only [hpow]
  linarith only [hinv_g1, hterm2_le, hcube]

private lemma errata3_freeBoundaryZ_lt_cube {ξ : ℝ} (hξ : 1 < ξ) {u₁ u₂ : ℝ → ℝ}
    (hu₂ : ContinuousOn u₂ (Set.Ici ξ)) :
    freeBoundaryZ 1 1 (1 + 1 / (1 - gaussianRatio 1)) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1)
      (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 0) 1 ξ u₁ u₂ < 1 * ξ ^ 3 := by
  set Pstar : ℝ := 1 + 1 / (1 - gaussianRatio 1)
  set N₁ : ℝ → ℝ := fun _ ↦ 1; set K₂ : ℝ → ℝ := fun _ ↦ 0
  have hξ0 : 0 < ξ := by linarith only [hξ]
  have hchi_pos := chi2Inf_pos (a := 1) (N₂ := N₁) (L₂ := N₁) (L_m := 1) hξ0 (by norm_num)
    (fun _ ↦ by dsimp [N₁]; norm_num) (fun _ ↦ by dsimp [N₁]; norm_num)
    hu₂ continuous_const continuous_const
  have hchi_le := chi2Inf_le (a := 1) (N_m := 1) (L_m := 1) (L_M := 1) (N₂ := N₁) (L₂ := N₁)
    (ξ := ξ) (u₂ := u₂) (by norm_num) hξ0 (by norm_num) (by norm_num)
    (fun _ ↦ by dsimp [N₁]; norm_num) (fun _ ↦ by dsimp [N₁]; norm_num)
    hu₂ continuous_const continuous_const
  have hg_ξ_pos := one_sub_gaussianRatio_pos ξ
  have hg_lt := strictMono_gaussianRatio hξ
  have hsolid_lt : (-1 + phi2Inf 1 1 N₁ N₁ K₂ ξ u₂) / chi2Inf 1 N₁ N₁ ξ u₂ <
      -(1 / (1 - gaussianRatio 1)) := by
    rw [show (1 : ℝ) * ξ * √(1 / 1) = ξ by norm_num, one_mul] at hchi_le
    have hinv1 := (inv_div (1 - gaussianRatio ξ) ξ).symm.trans_le (inv_anti₀ hchi_pos hchi_le)
    have hinv2 : 1 / (1 - gaussianRatio 1) < ξ / (1 - gaussianRatio ξ) :=
      (div_lt_div_of_pos_left zero_lt_one hg_ξ_pos (by linarith only [hg_lt])).trans
        (div_lt_div_of_pos_right hξ hg_ξ_pos)
    rw [phi2Inf_const_zero, add_zero]
    linarith only [hinv1, hinv2,
      show (-1 : ℝ) / chi2Inf 1 N₁ N₁ ξ u₂ = -(chi2Inf 1 N₁ N₁ ξ u₂)⁻¹ by ring]
  have hE_fn : ∀ η : ℝ, integE1 1 N₁ N₁ 1 u₁ η = Real.exp (-(η ^ 2 - 1)) := fun η ↦ by
    rw [integE1_const]; ring_nf
  have hE_le := integE1_const_le_one (a := 1) (cN := 1) (cL := 1) (by norm_num) (by norm_num)
    (by norm_num) hξ.le u₁
  have hIE_le : auxI 1 N₁ N₁ N₁ 1 ξ u₁ * integE1 1 N₁ N₁ 1 u₁ ξ ≤ 1 - 1 / ξ := by
    have hcont : ContinuousOn (fun s : ℝ ↦ 1 / (s ^ 2 * Real.exp (-(s ^ 2 - 1))) *
        Real.exp (-(ξ ^ 2 - 1))) (Set.Icc 1 ξ) :=
      (continuousOn_const.div ((continuousOn_pow 2).mul (Real.continuous_exp.comp
        ((continuous_pow 2).sub continuous_const).neg).continuousOn) fun s hs ↦
        mul_ne_zero (pow_ne_zero 2 (by linarith only [hs.1])) (Real.exp_pos _).ne').mul
        continuousOn_const
    have hint1 : IntervalIntegrable (fun s : ℝ ↦ N₁ (u₁ s) / (s ^ 2 * integE1 1 N₁ N₁ 1 u₁ s) *
        integE1 1 N₁ N₁ 1 u₁ ξ) volume 1 ξ :=
      (hcont.intervalIntegrable_of_Icc hξ.le).congr fun s _ ↦ by
        dsimp only [N₁]; rw [hE_fn s, hE_fn ξ]
    have hint2 : IntervalIntegrable (fun s : ℝ ↦ (s ^ 2)⁻¹) volume 1 ξ :=
      ((continuousOn_pow 2).inv₀ fun s hs ↦ pow_ne_zero 2 (by
        rw [Set.uIcc_of_le hξ.le] at hs; linarith only [hs.1])).intervalIntegrable
    rw [auxI_def, ← intervalIntegral.integral_mul_const,
      ← (integral_inv_sq (a := (1 : ℝ)) (b := ξ) (by norm_num) hξ0).trans (by norm_num :
        1 / (1 : ℝ) - 1 / ξ = 1 - 1 / ξ)]
    refine intervalIntegral.integral_mono_on hξ.le hint1 hint2 fun s hs ↦ ?_
    have hdiv_le : integE1 1 N₁ N₁ 1 u₁ ξ / integE1 1 N₁ N₁ 1 u₁ s ≤ 1 := by
      rw [hE_fn ξ, hE_fn s, ← Real.exp_sub, Real.exp_le_one_iff]
      have hsq : s ^ 2 ≤ ξ ^ 2 := pow_le_pow_left₀ (by linarith only [hs.1]) hs.2 2
      linarith only [hsq]
    dsimp only [N₁]
    rw [show 1 / (s ^ 2 * integE1 1 N₁ N₁ 1 u₁ s) * integE1 1 N₁ N₁ 1 u₁ ξ =
        (integE1 1 N₁ N₁ 1 u₁ ξ / integE1 1 N₁ N₁ 1 u₁ s) * (s ^ 2)⁻¹ by ring]
    exact mul_le_of_le_one_left (inv_nonneg.mpr (sq_nonneg s)) hdiv_le
  have hcoeff_lt : (1 : ℝ) ^ 2 / (16 * 1 ^ 2 * Real.pi ^ 2) < 1 := by
    rw [show (1 : ℝ) ^ 2 / (16 * 1 ^ 2 * Real.pi ^ 2) = 1 / (16 * Real.pi ^ 2) by ring,
      div_lt_one (by positivity [Real.pi_pos])]; linarith only [sixteen_pi_sq_ge]
  have h1sub_lt : 1 - 1 / ξ < ξ - 1 := by
    have hdiff : 0 < (ξ - 1) ^ 2 / ξ := div_pos (sq_pos_of_pos (sub_pos.mpr hξ)) hξ0
    have heq : ξ - 1 - (1 - 1 / ξ) = (ξ - 1) ^ 2 / ξ := by field_simp [hξ0.ne']
    linarith only [hdiff, heq]
  have h1sub_nn : 0 ≤ 1 - 1 / ξ := by have := (div_le_one hξ0).mpr hξ.le; linarith only [this]
  have hmul1 := mul_le_mul_of_nonneg_left hIE_le
    (by positivity [Real.pi_pos] : (0 : ℝ) ≤ 1 / (16 * Real.pi ^ 2))
  have hmul2 := mul_le_mul_of_nonneg_right (by linarith only [hcoeff_lt] :
    1 / (16 * Real.pi ^ 2) ≤ 1) h1sub_nn
  have hP_pos : 0 < Pstar := by have := one_sub_gaussianRatio_pos 1; dsimp only [Pstar]; positivity
  have h1 : (1 : ℝ) ^ 2 * Pstar * integE1 1 N₁ N₁ 1 u₁ ξ ≤ Pstar := by
    nlinarith only [hE_le, hP_pos]
  have hξ_cube : ξ < 1 * ξ ^ 3 := by
    have hsq : 1 < ξ ^ 2 := by nlinarith only [hξ]
    nlinarith only [hξ, hsq]
  rw [freeBoundaryZ_def, fluxQ_def, add_mul,
    show (1 : ℝ) ^ 2 * auxI 1 N₁ N₁ N₁ 1 ξ u₁ / (16 * 1 ^ 2 * Real.pi ^ 2) *
        integE1 1 N₁ N₁ 1 u₁ ξ =
      (1 / (16 * Real.pi ^ 2)) * (auxI 1 N₁ N₁ N₁ 1 ξ u₁ * integE1 1 N₁ N₁ 1 u₁ ξ) by ring]
  have hP_eq : Pstar - 1 / (1 - gaussianRatio 1) = 1 := by dsimp only [Pstar]; ring
  linarith only [hsolid_lt, hmul1, hmul2, h1sub_lt, h1, hξ_cube, hP_eq]

/-! ### Non-strict lower-endpoint sharpness counterexample -/

/-- Sharpness counterexample showing that the strict lower-endpoint inequality
`M α₀^3 < lowerBoundZ2Rep ... α₀ α₀` cannot be relaxed to `≤`: with `a = 1`, `α₀ = 1`, `k = 1`,
`M = 1`, `L_m = L_M = 1`, `N_m = N_M = 1`, `K_M = 1`, `N₁ = N₂ ≡ 1`, `L₁ = L₂ ≡ 1`, `K₁ ≡ 1`,
`K₂ ≡ 0`, `Ntilde = Ltilde = Ktilde = 1 / 100`, and `P^* = 1 + 1 / (1 - \mathcal{G}(1))`, all
repaired envelope bounds hold (`ε₂(α₀) < 1`, `M α₀^3 = Z₂^{\mathrm{rep}}(α₀)`,
`Z₁^{\mathrm{rep}}(\hat{ξ}) ≤ M \hat{ξ}^3`), yet `freeBoundaryZ < M ξ^3` for every `ξ > α₀` and
any continuous `(u₁, u₂)`, so no free boundary exists in `(α₀, xiHatRep)`. -/
theorem nonstrict_Z2_counterexample :
    (let a : ℝ := 1; let k : ℝ := 1; let M : ℝ := 1; let K_M : ℝ := 1; let L_M : ℝ := 1
    let L_m : ℝ := 1; let N_M : ℝ := 1; let N_m : ℝ := 1; let Ntilde₁ : ℝ := 1 / 100
    let Ltilde₁ : ℝ := 1 / 100; let Ktilde₁ : ℝ := 1 / 100; let Ntilde₂ : ℝ := 1 / 100
    let Ltilde₂ : ℝ := 1 / 100; let Ktilde₂ : ℝ := 1 / 100; let α₀ : ℝ := 1
    let Pstar : ℝ := 1 + 1 / (1 - gaussianRatio 1)
    let N₁ : ℝ → ℝ := fun _ ↦ 1; let N₂ : ℝ → ℝ := fun _ ↦ 1; let L₁ : ℝ → ℝ := fun _ ↦ 1
    let L₂ : ℝ → ℝ := fun _ ↦ 1; let K₁ : ℝ → ℝ := fun _ ↦ 1; let K₂ : ℝ → ℝ := fun _ ↦ 0
    let xiHat := xiHatRep a k Pstar K_M L_M L_m N_M N_m
      Ntilde₁ Ltilde₁ Ktilde₁ Ntilde₂ Ltilde₂ Ktilde₂ α₀
    0 < Pstar ∧
      epsilon2Rep a k K_M L_M L_m N_M N_m Ntilde₂ Ltilde₂ Ktilde₂ α₀ α₀ < 1 ∧
      M * α₀ ^ 3 = lowerBoundZ2Rep a Pstar L_M L_m N_M α₀ α₀ ∧
      upperBoundZ1Rep a k Pstar K_M L_M L_m N_M α₀ xiHat xiHat ≤ M * xiHat ^ 3 ∧
      (∀ ξ > α₀, ∀ u₁ u₂ : ℝ → ℝ,
        ContinuousOn u₁ (Set.Icc α₀ ξ) → ContinuousOn u₂ (Set.Ici ξ) →
          freeBoundaryZ a k Pstar N₁ N₂ L₁ L₂ K₁ K₂ α₀ ξ u₁ u₂ < M * ξ ^ 3) ∧
      ¬ ∃ ξstar, ∃ hξ : ξstar ∈ Set.Ioo α₀ xiHat,
        ∃ hεξ : epsilon2Rep a k K_M L_M L_m N_M N_m Ntilde₂ Ltilde₂ Ktilde₂ α₀ ξstar < 1,
          freeBoundaryZ a k Pstar N₁ N₂ L₁ L₂ K₁ K₂ α₀ ξstar
              (liquidSol a k Pstar N₁ L₁ K₁ α₀ ξstar)
              (solidSol (K_M := K_M) (L_M := L_M) (N_M := N_M) (Ntilde₂ := Ntilde₂)
                (Ltilde₂ := Ltilde₂) (Ktilde₂ := Ktilde₂) (N₂ := N₂) (L₂ := L₂) (K₂ := K₂)
                (by norm_num) (by norm_num) hξ.1.le (by norm_num) (by norm_num)
                (fun _ ↦ by norm_num) (fun _ ↦ by norm_num) (fun _ ↦ by norm_num)
                (fun _ _ ↦ by rw [sub_self, abs_zero]; positivity)
                (fun _ _ ↦ by rw [sub_self, abs_zero]; positivity)
                (fun _ _ ↦ by rw [sub_self, abs_zero]; positivity) hεξ) =
            M * ξstar ^ 3) := by
  intro a k M K_M L_M L_m N_M N_m Ntilde₁ Ltilde₁ Ktilde₁ Ntilde₂ Ltilde₂ Ktilde₂ α₀ Pstar
    N₁ N₂ L₁ L₂ K₁ K₂ xiHat
  have hP_pos : 0 < Pstar := by have := one_sub_gaussianRatio_pos 1; dsimp only [Pstar]; positivity
  have h2_bar1 := lt_xiBar1Rep_of_lt_one (by norm_num) hP_pos (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    errata3_epsilon1_two_lt_one
  have hbar1_3 := xiBar1Rep_lt_of_one_lt (by norm_num) hP_pos (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    errata3_one_lt_epsilon1_three
  obtain ⟨hε2_0, h2_bar2⟩ := epsilon2Rep_alpha0_and_lt_xiBar2Rep (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) errata3_epsilon2_two_lt_one
  have h2_hat : 2 < xiHat := by dsimp only [xiHat]; rw [xiHatRep_def]; exact lt_min h2_bar1 h2_bar2
  have hhat_3 : xiHat < 3 := (xiHatRep_le_left _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).trans_lt hbar1_3
  have hZ2_eq : M * α₀ ^ 3 = lowerBoundZ2Rep a Pstar L_M L_m N_M α₀ α₀ := by
    rw [lowerBoundZ2Rep_self, show a * α₀ * √(N_M / L_m) = 1 by
      dsimp only [a, α₀, N_M, L_m]; norm_num]
    dsimp only [M, α₀, Pstar, L_M]; ring
  have hlt_all : ∀ ξ > α₀, ∀ u₁ u₂ : ℝ → ℝ, ContinuousOn u₁ (Set.Icc α₀ ξ) →
      ContinuousOn u₂ (Set.Ici ξ) → freeBoundaryZ a k Pstar N₁ N₂ L₁ L₂ K₁ K₂ α₀ ξ u₁ u₂ <
        M * ξ ^ 3 := fun _ hξ _ _ _ hu₂ ↦ errata3_freeBoundaryZ_lt_cube hξ hu₂
  refine ⟨hP_pos, hε2_0, hZ2_eq, errata3_upperBoundZ1Rep_le h2_hat hhat_3, hlt_all, ?_⟩
  rintro ⟨ξstar, hξ, hεξ, heq⟩
  have hlt := hlt_all ξstar hξ.1 (liquidSol a k Pstar N₁ L₁ K₁ α₀ ξstar)
    (solidSol (K_M := K_M) (L_M := L_M) (N_M := N_M) (Ntilde₂ := Ntilde₂)
      (Ltilde₂ := Ltilde₂) (Ktilde₂ := Ktilde₂) (N₂ := N₂) (L₂ := L₂) (K₂ := K₂)
      (by norm_num) (by norm_num) hξ.1.le (by norm_num) (by norm_num)
      (fun _ ↦ by norm_num) (fun _ ↦ by norm_num) (fun _ ↦ by norm_num)
      (fun _ _ ↦ by rw [sub_self, abs_zero]; positivity)
      (fun _ _ ↦ by rw [sub_self, abs_zero]; positivity)
      (fun _ _ ↦ by rw [sub_self, abs_zero]; positivity) hεξ)
    (liquidSol_continuousOn _ _ _ _ _ _ _ _)
    (solidSol_continuous _ _ _ _ _ _ _ _ _ _ _ _).continuousOn
  linarith only [hlt, heq]

end StefanJoule
end Papers.arxiv_2311_03165

end
