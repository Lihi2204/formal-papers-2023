module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ira W. Herbst, Jesper Møller, Anne Marie Svane,
"The asymptotic distribution of the remainder in a certain base-β expansion",
arXiv:2312.09652, https://arxiv.org/abs/2312.09652.
Original paper copyright (c) 2023 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2312_09652.BlockRefinement

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.ContinuousMap.Weierstrass

/-!
# Total Variation Convergence and Exponential Rates for the Golden Ratio Remainder

Formalization of Theorem 3.3 (`\label{t:3}`, `main.tex:272-283`, `332-346`) of Herbst, Møller,
and Svane (2023):

- `l1NormUnit_remainderPdf_sub_goldenDensity_le` (`\eqref{e:r1}`): for any unit probability
  density $f \in D([0, 1])$, any smooth unit density $g \in CD([0, 1])$, and any $n \ge 1$,
  $\|f_n - f_\varphi\|_1 \le \|f - g\|_1 + \varphi^3 (\|g'\|_\infty + 1) \varphi^{-2n/3}$.
- `tvDistUnit_remainderPdf_le_of_isSmoothUnitPdf` (`\eqref{e:r3}`): when $f \in CD([0, 1])$,
  $d_{\mathrm{TV}}(P_n, P_\varphi) \le (\varphi^3 / 2) (\|f'\|_\infty + 1) \varphi^{-2n/3}$.
- `exists_isSmoothUnitPdf_l1NormUnit_sub_lt` (`main.tex:345`): density of $CD([0, 1])$ in
  $D([0, 1])$ with respect to the $L^1([0, 1))$ norm.
- `tendsto_l1NormUnit_remainderPdf_goldenDensity` and
  `tendsto_tvDistUnit_remainderPdf_goldenParryMeasure` (`\eqref{e:r2}`): for every
  $f \in D([0, 1])$, $\|f_n - f_\varphi\|_1 \to 0$ and $d_{\mathrm{TV}}(P_n, P_\varphi) \to 0$
  as $n \to \infty$.

## Source correspondence (`main.tex`)

- Theorem 3.3 (`\label{t:3}`, `\eqref{e:r1}`): `l1NormUnit_remainderPdf_sub_goldenDensity_le`.
- Theorem 3.3 (`\label{t:3}`, `\eqref{e:r2}`):
  `tendsto_l1NormUnit_remainderPdf_goldenDensity`,
  `tendsto_tvDistUnit_remainderPdf_goldenParryMeasure`.
- Theorem 3.3 (`\label{t:3}`, `\eqref{e:r3}`): `tvDistUnit_remainderPdf_le_of_isSmoothUnitPdf`.
-/

public section

namespace Papers.arxiv_2312_09652

open MeasureTheory Set Filter
open scoped BigOperators Topology Polynomial

section MainTheorem

private lemma l1NormUnit_remainderPdf_sub_goldenDensity_le_of_add {g : ℝ → ℝ}
    (hg : IsSmoothUnitPdf g) {n₁ n₂ : ℕ} (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂) :
    l1NormUnit (remainderPdf g (n₁ + n₂) - goldenDensity) ≤
      Real.goldenRatio ^ 2 * derivSupNormUnit g * Real.goldenRatio⁻¹ ^ n₁ +
        Real.goldenRatio⁻¹ ^ (2 * n₂ - 1) := by
  have habs : IntegrableOn (fun x ↦ |(remainderPdf g (n₁ + n₂) - goldenDensity) x|)
      (Ico 0 1) volume := by
    have hi : Integrable (fun x ↦ |(remainderPdf g (n₁ + n₂) - goldenDensity) x|)
        (volume.restrict (Ico 0 1)) := by
      simpa only [Real.norm_eq_abs] using
        ((integrableOn_remainderPdf hg.1.2.1 (by omega : 1 ≤ n₁ + n₂)).sub
          integrableOn_goldenDensity).integrable.norm
    exact hi
  rw [l1NormUnit_def]
  calc ∫ x in Ico (0 : ℝ) 1, |(remainderPdf g (n₁ + n₂) - goldenDensity) x|
      ≤ ∫ _x in Ico (0 : ℝ) 1,
          (Real.goldenRatio ^ 2 * derivSupNormUnit g * Real.goldenRatio⁻¹ ^ n₁ +
            Real.goldenRatio⁻¹ ^ (2 * n₂ - 1)) :=
        setIntegral_mono_on habs
          (integrableOn_const (hs := measure_Ico_lt_top.ne) (hC := ENNReal.coe_ne_top))
          measurableSet_Ico fun x hx ↦ remainderPdf_sub_goldenDensity_le hg hn₁ hn₂ hx
    _ = Real.goldenRatio ^ 2 * derivSupNormUnit g * Real.goldenRatio⁻¹ ^ n₁ +
          Real.goldenRatio⁻¹ ^ (2 * n₂ - 1) := by
        rw [setIntegral_const, Real.volume_real_Ico]
        norm_num

private lemma rpow_bound_of_ge_three {n : ℕ} (hn : 3 ≤ n) :
    Real.goldenRatio ^ 2 * Real.goldenRatio⁻¹ ^ (n - n / 3) ≤
      Real.goldenRatio ^ 3 * Real.goldenRatio ^ (-(2 * (n : ℝ) / 3)) ∧
    Real.goldenRatio⁻¹ ^ (2 * (n / 3) - 1) ≤
      Real.goldenRatio ^ 3 * Real.goldenRatio ^ (-(2 * (n : ℝ) / 3)) := by
  have hphi_pos : 0 < Real.goldenRatio := Real.goldenRatio_pos
  have hphi_ge1 : 1 ≤ Real.goldenRatio := Real.one_lt_goldenRatio.le
  have hinv_rpow : ∀ k : ℕ, Real.goldenRatio⁻¹ ^ k = Real.goldenRatio ^ (-(k : ℝ)) := by
    intro k
    rw [Real.rpow_neg hphi_pos.le, Real.rpow_natCast, inv_pow]
  have hpow3 : Real.goldenRatio ^ (3 : ℝ) = Real.goldenRatio ^ (3 : ℕ) := Real.rpow_natCast _ 3
  have hpow2 : Real.goldenRatio ^ (2 : ℝ) = Real.goldenRatio ^ (2 : ℕ) := Real.rpow_natCast _ 2
  have h_n3 : 3 * (n / 3) ≤ n := Nat.mul_div_le n 3
  have h_n3_hi : n ≤ 3 * (n / 3) + 2 := by omega
  have h_n3_real : (3 : ℝ) * ((n / 3 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast h_n3
  have h_n3_hi_real : (n : ℝ) ≤ 3 * ((n / 3 : ℕ) : ℝ) + 2 := by exact_mod_cast h_n3_hi
  have h_sub_real : ((n - n / 3 : ℕ) : ℝ) = (n : ℝ) - ((n / 3 : ℕ) : ℝ) :=
    Nat.cast_sub (Nat.div_le_self n 3)
  have h_sub2_real : ((2 * (n / 3) - 1 : ℕ) : ℝ) = 2 * ((n / 3 : ℕ) : ℝ) - 1 := by
    have hge1 : 1 ≤ 2 * (n / 3) := by omega
    rw [Nat.cast_sub hge1, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  refine ⟨?_, ?_⟩
  · rw [hinv_rpow, ← hpow2, ← Real.rpow_add hphi_pos, ← hpow3, ← Real.rpow_add hphi_pos]
    refine Real.rpow_le_rpow_of_exponent_le hphi_ge1 ?_
    rw [h_sub_real]
    linarith
  · rw [hinv_rpow, ← hpow3, ← Real.rpow_add hphi_pos]
    refine Real.rpow_le_rpow_of_exponent_le hphi_ge1 ?_
    rw [h_sub2_real]
    linarith

private lemma two_le_goldenRatio_cube_mul_rpow {n : ℕ} (hn : n ≤ 2) :
    (2 : ℝ) ≤ Real.goldenRatio ^ 3 * Real.goldenRatio ^ (-(2 * (n : ℝ) / 3)) := by
  have hphi_pos : 0 < Real.goldenRatio := Real.goldenRatio_pos
  have hphi_ge1 : 1 ≤ Real.goldenRatio := Real.one_lt_goldenRatio.le
  have hpow3 : Real.goldenRatio ^ (3 : ℝ) = Real.goldenRatio ^ (3 : ℕ) := Real.rpow_natCast _ 3
  have h_exp : (5 : ℝ) / 3 ≤ 3 + -(2 * (n : ℝ) / 3) := by
    have hn_real : (n : ℝ) ≤ 2 := by exact_mod_cast hn
    linarith
  have h_cube : (2 : ℝ) ^ (3 : ℕ) ≤ (Real.goldenRatio ^ ((5 : ℝ) / 3)) ^ (3 : ℕ) := by
    rw [← Real.rpow_natCast (Real.goldenRatio ^ ((5 : ℝ) / 3)) 3, ← Real.rpow_mul hphi_pos.le]
    have hmul : (5 : ℝ) / 3 * (3 : ℕ) = ((5 : ℕ) : ℝ) := by norm_num
    rw [hmul, Real.rpow_natCast Real.goldenRatio 5]
    have hphi5 : Real.goldenRatio ^ 5 = 5 * Real.goldenRatio + 3 := by
      have h2 := Real.goldenRatio_sq
      calc Real.goldenRatio ^ 5
          = Real.goldenRatio ^ 2 * Real.goldenRatio ^ 2 * Real.goldenRatio := by ring
        _ = (Real.goldenRatio + 1) * (Real.goldenRatio + 1) * Real.goldenRatio := by rw [h2]
        _ = (Real.goldenRatio ^ 2 + 2 * Real.goldenRatio + 1) * Real.goldenRatio := by ring
        _ = (3 * Real.goldenRatio + 2) * Real.goldenRatio := by rw [h2]; ring
        _ = 3 * Real.goldenRatio ^ 2 + 2 * Real.goldenRatio := by ring
        _ = 5 * Real.goldenRatio + 3 := by rw [h2]; ring
    rw [hphi5]
    nlinarith [Real.one_lt_goldenRatio]
  have h2_le_53 : (2 : ℝ) ≤ Real.goldenRatio ^ ((5 : ℝ) / 3) := by
    by_contra hlt
    push Not at hlt
    have hpow_lt : (Real.goldenRatio ^ ((5 : ℝ) / 3)) ^ (3 : ℕ) < (2 : ℝ) ^ (3 : ℕ) :=
      pow_lt_pow_left₀ hlt (Real.rpow_nonneg hphi_pos.le _) (by norm_num)
    linarith
  rw [← hpow3, ← Real.rpow_add hphi_pos]
  exact h2_le_53.trans (Real.rpow_le_rpow_of_exponent_le hphi_ge1 h_exp)

/-- Equation `\eqref{e:r1}` of Theorem 3.3 (`\label{t:3}`, `main.tex:272-275`): for any unit
pdf $f \in D([0, 1])$, any smooth unit pdf $g \in CD([0, 1])$, and any $n \ge 1$,
$\|f_n - f_\varphi\|_1 \le \|f - g\|_1 + \varphi^3 (\|g'\|_\infty + 1) \varphi^{-2n/3}$. -/
theorem l1NormUnit_remainderPdf_sub_goldenDensity_le {f g : ℝ → ℝ}
    (hf : IsUnitPdf f) (hg : IsSmoothUnitPdf g) {n : ℕ} (hn : 1 ≤ n) :
    l1NormUnit (remainderPdf f n - goldenDensity) ≤
      l1NormUnit (f - g) +
        Real.goldenRatio ^ 3 * (derivSupNormUnit g + 1) *
          Real.goldenRatio ^ (-(2 * (n : ℝ) / 3)) := by
  have hfn := isUnitPdf_remainderPdf hf hn
  have hgn := isUnitPdf_remainderPdf hg.1 hn
  have htri := l1NormUnit_sub_le_add (hfn.2.1.sub hgn.2.1) (hgn.2.1.sub integrableOn_goldenDensity)
  have hcon := l1NormUnit_remainderPdf_sub_le hf.2.1 hg.1.2.1 hn
  suffices hsmooth :
      l1NormUnit (remainderPdf g n - goldenDensity) ≤
        Real.goldenRatio ^ 3 * (derivSupNormUnit g + 1) *
          Real.goldenRatio ^ (-(2 * (n : ℝ) / 3)) by
    linarith
  rcases lt_or_ge n 3 with hn_lt3 | hn_ge3
  · have h_two : l1NormUnit (remainderPdf g n - goldenDensity) ≤ 2 := by
      have hzero : IntegrableOn (fun _ : ℝ ↦ (0 : ℝ)) (Ico 0 1) volume :=
        integrableOn_const (hs := measure_Ico_lt_top.ne) (hC := ENNReal.coe_ne_top)
      have htri2 := l1NormUnit_sub_le_add (hgn.2.1.sub hzero)
        (hzero.sub integrableOn_goldenDensity)
      have h1 : l1NormUnit (remainderPdf g n - fun _ : ℝ ↦ (0 : ℝ)) = 1 := by
        rw [l1NormUnit_def]
        have heq : EqOn (fun x ↦ |(remainderPdf g n - fun _ : ℝ ↦ (0 : ℝ)) x|)
            (remainderPdf g n) (Ico 0 1) :=
          fun x hx ↦ by simp only [Pi.sub_apply, sub_zero, abs_of_nonneg (hgn.1 x hx)]
        rw [setIntegral_congr_fun measurableSet_Ico heq, hgn.2.2]
      have h2 : l1NormUnit ((fun _ : ℝ ↦ (0 : ℝ)) - goldenDensity) = 1 := by
        rw [l1NormUnit_def]
        have heq : EqOn (fun x ↦ |((fun _ : ℝ ↦ (0 : ℝ)) - goldenDensity) x|)
            goldenDensity (Ico 0 1) :=
          fun x _ ↦ by simp only [Pi.sub_apply, zero_sub, abs_neg,
            abs_of_nonneg (goldenDensity_nonneg x)]
        rw [setIntegral_congr_fun measurableSet_Ico heq, setIntegral_goldenDensity]
      linarith
    have h_rpow := two_le_goldenRatio_cube_mul_rpow (by omega : n ≤ 2)
    have h_nonneg : 0 ≤ Real.goldenRatio ^ 3 * Real.goldenRatio ^ (-(2 * (n : ℝ) / 3)) :=
      mul_nonneg (pow_nonneg Real.goldenRatio_pos.le 3) (Real.rpow_nonneg Real.goldenRatio_pos.le _)
    have h_mul : Real.goldenRatio ^ 3 * Real.goldenRatio ^ (-(2 * (n : ℝ) / 3)) * 1 ≤
        Real.goldenRatio ^ 3 * Real.goldenRatio ^ (-(2 * (n : ℝ) / 3)) *
          (derivSupNormUnit g + 1) :=
      mul_le_mul_of_nonneg_left (by linarith [derivSupNormUnit_nonneg g]) h_nonneg
    linarith [show Real.goldenRatio ^ 3 * (derivSupNormUnit g + 1) *
        Real.goldenRatio ^ (-(2 * (n : ℝ) / 3)) =
      Real.goldenRatio ^ 3 * Real.goldenRatio ^ (-(2 * (n : ℝ) / 3)) *
        (derivSupNormUnit g + 1) by ring]
  · set n₂ := n / 3
    set n₁ := n - n₂
    have hn₂ : 1 ≤ n₂ := Nat.div_pos hn_ge3 (by norm_num)
    have hn₁ : 1 ≤ n₁ := by omega
    have hsum_n : n₁ + n₂ = n := Nat.sub_add_cancel (Nat.div_le_self n 3)
    have hbase := l1NormUnit_remainderPdf_sub_goldenDensity_le_of_add hg hn₁ hn₂
    rw [hsum_n] at hbase
    obtain ⟨hb1, hb2⟩ := rpow_bound_of_ge_three hn_ge3
    have h1 : Real.goldenRatio ^ 2 * derivSupNormUnit g * Real.goldenRatio⁻¹ ^ n₁ ≤
        Real.goldenRatio ^ 3 * derivSupNormUnit g * Real.goldenRatio ^ (-(2 * (n : ℝ) / 3)) := by
      have hm := mul_le_mul_of_nonneg_left hb1 (derivSupNormUnit_nonneg g)
      linarith [show derivSupNormUnit g * (Real.goldenRatio ^ 2 * Real.goldenRatio⁻¹ ^ n₁) =
        Real.goldenRatio ^ 2 * derivSupNormUnit g * Real.goldenRatio⁻¹ ^ n₁ by ring,
        show derivSupNormUnit g * (Real.goldenRatio ^ 3 * Real.goldenRatio ^ (-(2 * (n : ℝ) / 3))) =
        Real.goldenRatio ^ 3 * derivSupNormUnit g * Real.goldenRatio ^ (-(2 * (n : ℝ) / 3)) by ring]
    linarith [show Real.goldenRatio ^ 3 * (derivSupNormUnit g + 1) *
        Real.goldenRatio ^ (-(2 * (n : ℝ) / 3)) =
      Real.goldenRatio ^ 3 * derivSupNormUnit g * Real.goldenRatio ^ (-(2 * (n : ℝ) / 3)) +
        Real.goldenRatio ^ 3 * Real.goldenRatio ^ (-(2 * (n : ℝ) / 3)) by ring]

/-- Equation `\eqref{e:r3}` of Theorem 3.3 (`\label{t:3}`, `main.tex:280-283`): when
$f \in CD([0, 1])$, the remainder distribution $P_n$ converges to $P_\varphi$ exponentially fast
in total variation:
$d_{\mathrm{TV}}(P_n, P_\varphi) \le (\varphi^3 / 2) (\|f'\|_\infty + 1) \varphi^{-2n/3}$. -/
theorem tvDistUnit_remainderPdf_le_of_isSmoothUnitPdf {f : ℝ → ℝ}
    (hf : IsSmoothUnitPdf f) {n : ℕ} (hn : 1 ≤ n) :
    tvDistUnit (pdfMeasure (remainderPdf f n)) goldenParryMeasure ≤
      (Real.goldenRatio ^ 3 / 2) * (derivSupNormUnit f + 1) *
        Real.goldenRatio ^ (-(2 * (n : ℝ) / 3)) := by
  rw [← pdfMeasure_goldenDensity,
    tvDistUnit_pdfMeasure_eq_half_l1NormUnit (isUnitPdf_remainderPdf hf.1 hn)
      isUnitPdf_goldenDensity]
  have h1 := l1NormUnit_remainderPdf_sub_goldenDensity_le hf.1 hf hn
  have hself : l1NormUnit (f - f) = 0 := by simp [l1NormUnit_def]
  rw [hself, zero_add] at h1
  linarith

/-- Density of $CD([0, 1])$ in $D([0, 1])$ with respect to the $L^1([0, 1))$ norm
(`main.tex:345`): every unit pdf $f$ on $[0, 1)$ can be approximated arbitrarily closely in $L^1$
by a function $g \in CD([0, 1])$. -/
theorem exists_isSmoothUnitPdf_l1NormUnit_sub_lt {f : ℝ → ℝ} (hf : IsUnitPdf f)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g : ℝ → ℝ, IsSmoothUnitPdf g ∧ l1NormUnit (f - g) < ε := by
  set δ : ℝ := min (ε / 6) (1 / 4)
  have hδ_pos : 0 < δ := lt_min (by linarith) (by norm_num)
  have hδ_le_eps : δ ≤ ε / 6 := min_le_left _ _
  have hδ_le_quarter : δ ≤ 1 / 4 := min_le_right _ _
  let f₀ : ℝ → ℝ := (Ico 0 1).indicator f
  have hf₀_int : Integrable f₀ volume := (integrable_indicator_iff measurableSet_Ico).mpr hf.2.1
  obtain ⟨h, _, hh_l1, hh_cont, hh_int⟩ :=
    hf₀_int.exists_hasCompactSupport_integral_sub_le hδ_pos
  obtain ⟨P, hP_near⟩ := exists_polynomial_near_of_continuousOn 0 1 h hh_cont.continuousOn δ hδ_pos
  let u : ℝ → ℝ := fun x ↦ (Real.sqrt ((P.eval x) ^ 2 + δ ^ 2) + P.eval x) / 2
  have hu_pos : ∀ x : ℝ, 0 < u x := by
    intro x
    dsimp only [u]
    have hlt : |P.eval x| < Real.sqrt ((P.eval x) ^ 2 + δ ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith [sq_pos_of_pos hδ_pos])
    linarith [neg_abs_le (P.eval x)]
  have hP_diff : Differentiable ℝ (fun x ↦ P.eval x) := P.differentiable
  have hsq_diff : Differentiable ℝ (fun x ↦ (P.eval x) ^ 2 + δ ^ 2) :=
    (hP_diff.pow 2).add_const _
  have hsqrt_diff : Differentiable ℝ (fun x ↦ Real.sqrt ((P.eval x) ^ 2 + δ ^ 2)) :=
    Differentiable.sqrt hsq_diff fun x ↦ by positivity
  have hu_diff : Differentiable ℝ u := (hsqrt_diff.add hP_diff).div_const 2
  have hu_deriv_cont : Continuous (deriv u) := by
    have hPd_cont : Continuous (deriv fun x ↦ P.eval x) := by
      have heq : (deriv fun x ↦ P.eval x) = fun x ↦ P.derivative.eval x :=
        funext fun x ↦ P.deriv
      rw [heq]
      exact P.derivative.continuous
    have h_eq : deriv u = fun x ↦
        ((2 * P.eval x * deriv (fun y ↦ P.eval y) x) /
            (2 * Real.sqrt ((P.eval x) ^ 2 + δ ^ 2)) +
          deriv (fun y ↦ P.eval y) x) / 2 := by
      ext x
      dsimp only [u]
      rw [deriv_div_const, deriv_fun_add (hsqrt_diff.differentiableAt) hP_diff.differentiableAt,
        deriv_sqrt hsq_diff.differentiableAt (by positivity), deriv_add_const]
      simp only [sq, deriv_fun_mul hP_diff.differentiableAt hP_diff.differentiableAt]
      ring
    rw [h_eq]
    refine Continuous.div_const (Continuous.add ?_ hPd_cont) 2
    refine Continuous.div (by fun_prop) (by fun_prop) fun x ↦ ?_
    exact mul_ne_zero (by norm_num) (ne_of_gt (Real.sqrt_pos.mpr (by positivity)))
  have hu_int : IntegrableOn u (Ico 0 1) volume :=
    hu_diff.continuous.integrableOn_Icc.mono_set Ico_subset_Icc_self
  have hu_pt : ∀ x ∈ Ico (0 : ℝ) 1, |u x - f x| ≤ (3 / 2) * δ + |h x - f x| := by
    intro x hx
    have h1 : |u x - max (P.eval x) 0| ≤ δ / 2 := by
      dsimp only [u]
      have hmax : max (P.eval x) 0 = (|P.eval x| + P.eval x) / 2 := by
        rcases le_total 0 (P.eval x) with hp | hn
        · simp [max_eq_left hp, abs_of_nonneg hp]
        · simp [max_eq_right hn, abs_of_nonpos hn]
      rw [hmax]
      have hsub_eq : (Real.sqrt ((P.eval x) ^ 2 + δ ^ 2) + P.eval x) / 2 -
          (|P.eval x| + P.eval x) / 2 =
          (Real.sqrt ((P.eval x) ^ 2 + δ ^ 2) - |P.eval x|) / 2 := by ring
      rw [hsub_eq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hge0 : 0 ≤ Real.sqrt ((P.eval x) ^ 2 + δ ^ 2) - |P.eval x| := by
        rw [← Real.sqrt_sq_eq_abs]
        exact sub_nonneg.mpr (Real.sqrt_le_sqrt (by linarith [sq_nonneg δ]))
      have hle_d : Real.sqrt ((P.eval x) ^ 2 + δ ^ 2) - |P.eval x| ≤ δ := by
        have hsq : Real.sqrt ((P.eval x) ^ 2 + δ ^ 2) ≤ |P.eval x| + δ :=
          Real.sqrt_le_iff.mpr
            ⟨by positivity, by nlinarith [sq_abs (P.eval x), abs_nonneg (P.eval x)]⟩
        linarith
      rw [abs_of_nonneg hge0]
      linarith
    have h2 : |max (P.eval x) 0 - f x| ≤ |P.eval x - f x| := by
      have hf0 := hf.1 x hx
      rcases le_total 0 (P.eval x) with hp | hn
      · rw [max_eq_left hp]
      · rw [max_eq_right hn, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
        linarith
    have h3 : |P.eval x - h x| ≤ δ := (hP_near x (Ico_subset_Icc_self hx)).le
    have htri1 : |u x - f x| ≤ |u x - max (P.eval x) 0| + |max (P.eval x) 0 - f x| :=
      abs_sub_le _ _ _
    have htri2 : |P.eval x - f x| ≤ |P.eval x - h x| + |h x - f x| := abs_sub_le _ _ _
    linarith
  have hh_ico : (∫ x in Ico (0 : ℝ) 1, |h x - f x|) ≤ δ := by
    have heq : EqOn (fun x ↦ |h x - f x|) (fun x ↦ ‖f₀ x - h x‖) (Ico 0 1) := by
      intro x hx
      simp [f₀, Set.indicator_of_mem hx, Real.norm_eq_abs, abs_sub_comm]
    rw [setIntegral_congr_fun measurableSet_Ico heq]
    calc (∫ x in Ico (0 : ℝ) 1, ‖f₀ x - h x‖)
        ≤ ∫ x, ‖f₀ x - h x‖ :=
          setIntegral_le_integral (hf₀_int.sub hh_int).norm
            (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
      _ ≤ δ := hh_l1
  have hu_l1 : l1NormUnit (u - f) ≤ (5 / 2) * δ := by
    rw [l1NormUnit_def]
    have habs_uf : IntegrableOn (fun x ↦ |(u - f) x|) (Ico 0 1) volume := by
      have hi : Integrable (fun x ↦ |(u - f) x|) (volume.restrict (Ico 0 1)) := by
        simpa only [Real.norm_eq_abs] using (hu_int.sub hf.2.1).integrable.norm
      exact hi
    have habs_hf : IntegrableOn (fun x ↦ |h x - f x|) (Ico 0 1) volume := by
      have hi : Integrable (fun x ↦ |h x - f x|) (volume.restrict (Ico 0 1)) := by
        simpa only [Real.norm_eq_abs, Pi.sub_apply] using
          ((hh_cont.continuousOn.integrableOn_Icc.mono_set Ico_subset_Icc_self).sub
            hf.2.1).integrable.norm
      exact hi
    have hconst : IntegrableOn (fun _ : ℝ ↦ (3 / 2) * δ) (Ico 0 1) volume :=
      integrableOn_const (hs := measure_Ico_lt_top.ne) (hC := ENNReal.coe_ne_top)
    calc ∫ x in Ico (0 : ℝ) 1, |(u - f) x|
        ≤ ∫ x in Ico (0 : ℝ) 1, ((3 / 2) * δ + |h x - f x|) :=
          setIntegral_mono_on habs_uf (hconst.add habs_hf) measurableSet_Ico hu_pt
      _ = (∫ _x in Ico (0 : ℝ) 1, (3 / 2) * δ) + (∫ x in Ico (0 : ℝ) 1, |h x - f x|) :=
          integral_add hconst habs_hf
      _ ≤ (3 / 2) * δ + δ := by
          rw [setIntegral_const, Real.volume_real_Ico]
          norm_num
          linarith
      _ = (5 / 2) * δ := by ring
  set Z : ℝ := ∫ x in Ico (0 : ℝ) 1, u x
  have hZ_diff : |Z - 1| ≤ (5 / 2) * δ := by
    have hZ_sub : Z - 1 = ∫ x in Ico (0 : ℝ) 1, (u x - f x) := by
      calc Z - 1
          = (∫ x in Ico (0 : ℝ) 1, u x) - ∫ x in Ico (0 : ℝ) 1, f x := by
            dsimp only [Z]; rw [hf.2.2]
        _ = ∫ x in Ico (0 : ℝ) 1, (u x - f x) := (integral_sub hu_int hf.2.1).symm
    rw [hZ_sub]
    exact abs_integral_le_integral_abs.trans hu_l1
  have hZ_pos : 0 < Z := by
    have := (abs_sub_le_iff.mp hZ_diff).2
    linarith
  let g : ℝ → ℝ := fun x ↦ Z⁻¹ * u x
  have hg_smooth : IsSmoothUnitPdf g := by
    refine ⟨⟨fun x _ ↦ mul_nonneg (inv_nonneg.mpr hZ_pos.le) (hu_pos x).le,
      hu_int.const_mul Z⁻¹, ?_⟩,
      continuousOn_const.mul hu_diff.continuous.continuousOn,
      ((differentiable_const Z⁻¹).mul hu_diff).differentiableOn, ?_⟩
    · dsimp only [g, Z]
      rw [integral_const_mul, inv_mul_cancel₀ hZ_pos.ne']
    · have hcont_abs : Continuous (fun x ↦ |deriv g x|) := by
        have heq : deriv g = fun x ↦ Z⁻¹ * deriv u x :=
          funext fun x ↦ deriv_const_mul Z⁻¹ hu_diff.differentiableAt
        rw [heq]
        exact (continuous_const.mul hu_deriv_cont).abs
      exact (isCompact_Icc.bddAbove_image hcont_abs.continuousOn).mono
        (image_mono Ioo_subset_Icc_self)
  have hgu_l1 : l1NormUnit (g - u) ≤ (5 / 2) * δ := by
    rw [l1NormUnit_def]
    have heq : EqOn (fun x ↦ |(g - u) x|) (fun x ↦ |Z⁻¹ - 1| * u x) (Ico 0 1) := by
      intro x _
      dsimp only [Pi.sub_apply, g]
      rw [show Z⁻¹ * u x - u x = (Z⁻¹ - 1) * u x by ring, abs_mul, abs_of_pos (hu_pos x)]
    rw [setIntegral_congr_fun measurableSet_Ico heq, integral_const_mul]
    change |Z⁻¹ - 1| * Z ≤ (5 / 2) * δ
    have hZ_inv : |Z⁻¹ - 1| * Z = |1 - Z| := by
      calc |Z⁻¹ - 1| * Z
          = |Z⁻¹ - 1| * |Z| := by rw [abs_of_pos hZ_pos]
        _ = |(Z⁻¹ - 1) * Z| := (abs_mul _ _).symm
        _ = |1 - Z| := by rw [sub_mul, inv_mul_cancel₀ hZ_pos.ne', one_mul, abs_sub_comm]
    rw [hZ_inv, abs_sub_comm]
    exact hZ_diff
  refine ⟨g, hg_smooth, ?_⟩
  have htri := l1NormUnit_sub_le_add (hf.2.1.sub hu_int) (hu_int.sub hg_smooth.1.2.1)
  rw [l1NormUnit_sub_comm f u, l1NormUnit_sub_comm u g] at htri
  linarith

/-- Equation `\eqref{e:r2}` of Theorem 3.3 (`\label{t:3}`, `main.tex:277-279`, `341-345`):
for every unit pdf $f \in D([0, 1])$, $\|f_n - f_\varphi\|_1 \to 0$ as $n \to \infty$. -/
theorem tendsto_l1NormUnit_remainderPdf_goldenDensity {f : ℝ → ℝ} (hf : IsUnitPdf f) :
    Tendsto (fun n ↦ l1NormUnit (remainderPdf f n - goldenDensity)) atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨g, hg, hfg⟩ := exists_isSmoothUnitPdf_l1NormUnit_sub_lt hf (half_pos hε)
  set C : ℝ := Real.goldenRatio ^ 3 * (derivSupNormUnit g + 1)
  have hC_pos : 0 < C :=
    mul_pos (pow_pos Real.goldenRatio_pos 3) (by linarith [derivSupNormUnit_nonneg g])
  have h_rpow_tendsto :
      Tendsto (fun n : ℕ ↦ Real.goldenRatio ^ (-(2 * (n : ℝ) / 3))) atTop (nhds 0) := by
    have h_exp : Tendsto (fun n : ℕ ↦ -(2 * (n : ℝ) / 3)) atTop atBot := by
      have h1 : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
      have h2 : Tendsto (fun n : ℕ ↦ (2 / 3 : ℝ) * (n : ℝ)) atTop atTop :=
        Tendsto.const_mul_atTop (by norm_num) h1
      have h3 : Tendsto (fun n : ℕ ↦ -((2 / 3 : ℝ) * (n : ℝ))) atTop atBot :=
        tendsto_neg_atTop_atBot.comp h2
      exact h3.congr fun n ↦ by ring
    exact (tendsto_rpow_atBot_of_base_gt_one Real.goldenRatio Real.one_lt_goldenRatio).comp h_exp
  have h_prod_tendsto :
      Tendsto (fun n : ℕ ↦ C * Real.goldenRatio ^ (-(2 * (n : ℝ) / 3))) atTop (nhds 0) := by
    simpa only [mul_zero] using h_rpow_tendsto.const_mul C
  rw [Metric.tendsto_atTop] at h_prod_tendsto
  obtain ⟨N₀, hN₀⟩ := h_prod_tendsto (ε / 2) (half_pos hε)
  refine ⟨max N₀ 1, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := (le_max_right N₀ 1).trans hn
  have hN : N₀ ≤ n := (le_max_left N₀ 1).trans hn
  have h_tail : C * Real.goldenRatio ^ (-(2 * (n : ℝ) / 3)) < ε / 2 := by
    have hdist := hN₀ n hN
    rw [Real.dist_eq, sub_zero, abs_of_nonneg
      (mul_nonneg hC_pos.le (Real.rpow_nonneg Real.goldenRatio_pos.le _))] at hdist
    exact hdist
  have h_bound := l1NormUnit_remainderPdf_sub_goldenDensity_le hf hg hn1
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (l1NormUnit_nonneg _)]
  linarith

/-- Equation `\eqref{e:r2}` of Theorem 3.3 (`\label{t:3}`, `main.tex:277-279`): for every
initial probability density $f \in D([0, 1])$, the distribution $P_n$ of $T_\varphi^n(X)$
converges in total variation to the Parry measure $P_\varphi$:
$\lim_{n \to \infty} d_{\mathrm{TV}}(P_n, P_\varphi) = 0$. -/
theorem tendsto_tvDistUnit_remainderPdf_goldenParryMeasure {f : ℝ → ℝ} (hf : IsUnitPdf f) :
    Tendsto (fun n ↦ tvDistUnit (pdfMeasure (remainderPdf f n)) goldenParryMeasure)
      atTop (nhds 0) := by
  have h_eq : ∀ᶠ n in atTop,
      tvDistUnit (pdfMeasure (remainderPdf f n)) goldenParryMeasure =
        (1 / 2) * l1NormUnit (remainderPdf f n - goldenDensity) := by
    rw [eventually_atTop]
    refine ⟨1, fun n hn ↦ ?_⟩
    rw [← pdfMeasure_goldenDensity,
      tvDistUnit_pdfMeasure_eq_half_l1NormUnit (isUnitPdf_remainderPdf hf hn)
        isUnitPdf_goldenDensity]
  refine Tendsto.congr' (EventuallyEq.symm h_eq) ?_
  simpa only [mul_zero] using (tendsto_l1NormUnit_remainderPdf_goldenDensity hf).const_mul (1 / 2)

end MainTheorem

end Papers.arxiv_2312_09652
