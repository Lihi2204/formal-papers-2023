module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Szilárd Csaba László, "On the convergence
   of an inertial proximal algorithm with a Tikhonov regularization term", arXiv:2302.02115,
   https://arxiv.org/abs/2302.02115v4. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.VariationalAnalysis.TikhonovRegularization
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2302_02115.Algorithm

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Papers.arxiv_2302_02115.TikhonovPath
import Papers.arxiv_2302_02115.WeakConvergence
import TauCeti.Analysis.Convex.Subdifferential

/-!
# Strong Convergence for Constant Unit Stepsize in (PIATR)

Formalization of the full strong convergence theorem for constant unit stepsize
($\lambda_k \equiv 1$, $\delta = 0$) from Szilárd Csaba László's preprint *On the convergence of an
inertial proximal algorithm with a Tikhonov regularization term* (`arXiv:2302.02115v4`). All
results are proved under standard Lean axioms.

## Main declarations

- `strong_convergence_unit_step`: full strong convergence $x_n \to x^*$ to the minimal-norm global
  minimizer of $f$ in the unit-stepsize subcritical regime ($0 < q < 1$, $1 < p < q + 1$,
  $\lambda_k \equiv 1$), together with the exact convergence rates for $\|x_n - \bar{x}_n\|$,
  $f_n(x_n) - f_n(\bar{x}_n)$, $\|x_n - x_{n-1}\|^2$, $\|u_n\|^2$, and
  $f(x_n) - \min_{\mathcal{H}} f$ across all three subregimes $p \le 2q$,
  $2q < p \le (3q + 1)/2$, and $(3q + 1)/2 < p < q + 1$, and the weighted summability estimates
  when $2q < p < q + 1$.

## Source correspondence

- `\label{strconvergencelambda1}`: `strong_convergence_unit_step`.

## Formalization Notes

None.
-/

public section

open Filter Finset Set Topology
open scoped Asymptotics InnerProductSpace NNReal ENNReal

namespace Papers.arxiv_2302_02115

/-! ### 1. Infimum finiteness, power-ratio limits, and summation helpers -/

section Helpers

private lemma iInf_eq_of_isMinOn {H : Type*} {f : H → EReal}
    (hf_prop : VariationalAnalysis.IsProperPotential f)
    {xStar : H} (hxStar : IsMinOn f Set.univ xStar) :
    (⨅ z : H, f z) = f xStar ∧ f xStar ≠ ⊥ ∧ f xStar ≠ ⊤ := by
  obtain ⟨z₀, hz₀⟩ := hf_prop.exists_ne_top
  exact ⟨le_antisymm (iInf_le f xStar) (le_iInf (isMinOn_univ_iff.mp hxStar)),
    hf_prop.ne_bot xStar, ne_top_of_le_ne_top hz₀ (isMinOn_univ_iff.mp hxStar z₀)⟩

private lemma piatrSeq_apply_ne_top {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {f : H → EReal}
    (hf_prop : VariationalAnalysis.IsProperPotential f)
    (hf_conv : Convex ℝ {p : H × ℝ | f p.1 ≤ p.2}) (hf_lsc : LowerSemicontinuous f)
    {xStar : H} (hxStar : IsMinOn f Set.univ xStar) (α q c p : ℝ) {lam : ℝ} (hlam : 0 < lam)
    (delta : ℝ) (x₀ x₁ : H) {k : ℕ} (hk : 2 ≤ k) :
    f (piatrSeq f α q c p lam delta x₀ x₁ k) ≠ ⊤ ∧
      0 ≤ (f (piatrSeq f α q c p lam delta x₀ x₁ k)).toReal - (f xStar).toReal := by
  have htop := TauCeti.ne_top_of_mem_subdifferential (innerₗ H)
    (sdiSubgrad_mem_subdifferential hf_prop hf_conv hf_lsc α q c p hlam delta x₀ x₁ hk)
  have ⟨_, hbot, _⟩ := iInf_eq_of_isMinOn hf_prop hxStar
  exact ⟨htop, sub_nonneg.mpr (EReal.toReal_le_toReal (isMinOn_univ_iff.mp hxStar _) hbot htop)⟩

private lemma tikhonovFunc_gap_nonneg {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {f : H → EReal}
    (hf_prop : VariationalAnalysis.IsProperPotential f)
    (hf_conv : Convex ℝ {p : H × ℝ | f p.1 ≤ p.2}) (hf_lsc : LowerSemicontinuous f)
    {xStar : H} (hxStar : IsMinOn f Set.univ xStar) (α q : ℝ) {c : ℝ} (hc : 0 < c) (p : ℝ)
    {lam : ℝ} (hlam : 0 < lam) (delta : ℝ) (x₀ x₁ : H) {k : ℕ} (hk : 2 ≤ k) :
    0 ≤ (VariationalAnalysis.tikhonovFunc f (tikhSeq c p k)
        (piatrSeq f α q c p lam delta x₀ x₁ k)).toReal -
      (VariationalAnalysis.tikhonovFunc f (tikhSeq c p k)
        (VariationalAnalysis.tikhonovMin f (tikhSeq c p k))).toReal := by
  have hx_top := (piatrSeq_apply_ne_top hf_prop hf_conv hf_lsc hxStar α q c p hlam delta
    x₀ x₁ hk).1
  have hquad := tikhonovFunc_tikhSeq_add_sq_le hf_prop hf_conv hf_lsc hc p (by omega : 1 ≤ k) hx_top
  linarith [mul_nonneg (half_pos (tikhSeq_pos hc p (by omega : 1 ≤ k))).le
    (sq_nonneg ‖piatrSeq f α q c p lam delta x₀ x₁ k -
      VariationalAnalysis.tikhonovMin f (tikhSeq c p k)‖)]

private lemma tendsto_natCast_sub_div (m : ℕ) :
    Tendsto (fun k : ℕ ↦ ((k - m : ℕ) : ℝ) / (k : ℝ)) atTop (𝓝 1) := by
  have h1 := (tendsto_const_nhds (x := (1 : ℝ))).sub
    ((tendsto_const_nhds (x := (m : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
  rw [sub_zero] at h1
  exact h1.congr' ((eventually_ge_atTop (max m 1)).mono fun k hk ↦ by
    dsimp only; rw [Nat.cast_sub ((le_max_left m 1).trans hk)]
    field_simp [(Nat.cast_pos.mpr ((le_max_right m 1).trans hk)).ne'])

private lemma tendsto_natCast_sub_rpow_div_rpow (m : ℕ) (γ : ℝ) :
    Tendsto (fun k : ℕ ↦ ((k - m : ℕ) : ℝ) ^ γ / (k : ℝ) ^ γ) atTop (𝓝 1) := by
  have h : Tendsto (fun k : ℕ ↦ (((k - m : ℕ) : ℝ) / (k : ℝ)) ^ γ) atTop (𝓝 1) := by
    simpa only [Real.one_rpow, Function.comp_def] using
      ((Real.continuousAt_rpow_const (1 : ℝ) γ (Or.inl one_ne_zero)).tendsto.comp
        (tendsto_natCast_sub_div m))
  exact h.congr' ((eventually_ge_atTop m).mono fun _ _ ↦ by
    dsimp only; rw [Real.div_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)])

private lemma tendsto_natCast_pred2_sub_pred1_rpow_div (γ : ℝ) :
    Tendsto (fun k : ℕ ↦ (((k - 2 : ℕ) : ℝ) ^ γ - ((k - 1 : ℕ) : ℝ) ^ γ) / (k : ℝ) ^ (γ - 1))
      atTop (𝓝 (-γ)) := by
  have hsh := (tendsto_natCast_pred_sub_rpow_div γ).comp (tendsto_sub_atTop_nat 1)
  simpa only [mul_one] using (hsh.mul (tendsto_natCast_sub_rpow_div_rpow 1 (γ - 1))).congr'
    ((eventually_ge_atTop 2).mono fun k hk ↦ by
      have hk1 : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hk0 : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
      simp only [Function.comp_apply, show k - 1 - 1 = k - 2 by omega]
      field_simp [(Real.rpow_pos_of_pos hk1 (γ - 1)).ne', (Real.rpow_pos_of_pos hk0 (γ - 1)).ne'])

private lemma tendsto_natCast_second_diff_pred_rpow_div (γ : ℝ) :
    Tendsto (fun k : ℕ ↦ (((k - 2 : ℕ) : ℝ) ^ γ + (k : ℝ) ^ γ - 2 * ((k - 1 : ℕ) : ℝ) ^ γ) /
        (k : ℝ) ^ (γ - 2)) atTop (𝓝 (γ * (γ - 1))) := by
  have hsh := (tendsto_natCast_second_diff_rpow_div γ).comp (tendsto_sub_atTop_nat 1)
  simpa only [mul_one] using (hsh.mul (tendsto_natCast_sub_rpow_div_rpow 1 (γ - 2))).congr'
    ((eventually_ge_atTop 2).mono fun k hk ↦ by
      have hk1 : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hk0 : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
      simp only [Function.comp_apply, show k - 1 + 1 = k by omega, show k - 1 - 1 = k - 2 by omega]
      rw [add_comm ((k : ℝ) ^ γ) (((k - 2 : ℕ) : ℝ) ^ γ)]
      field_simp [(Real.rpow_pos_of_pos hk1 (γ - 2)).ne', (Real.rpow_pos_of_pos hk0 (γ - 2)).ne'])

private lemma tendsto_pred_diff_mul_rpow_zero (γ : ℝ) {e : ℝ} (he : e < 0) :
    Tendsto (fun k : ℕ ↦ ((((k - 1 : ℕ) : ℝ) ^ γ - (k : ℝ) ^ γ) / (k : ℝ) ^ (γ - 1)) *
      (k : ℝ) ^ e) atTop (𝓝 0) := by
  simpa only [mul_zero] using
    (tendsto_natCast_pred_sub_rpow_div γ).mul (tendsto_natCast_rpow_zero he)

private lemma tendsto_const_mul_rpow_zero (C : ℝ) {e : ℝ} (he : e < 0) :
    Tendsto (fun k : ℕ ↦ C * (k : ℝ) ^ e) atTop (𝓝 0) := by
  simpa only [mul_zero] using (tendsto_natCast_rpow_zero he).const_mul C

private lemma eventually_bounds_of_tendsto_div_rpow_pos {g : ℕ → ℝ} {γ L : ℝ} (hL : 0 < L)
    (hlim : Tendsto (fun k : ℕ ↦ g k / (k : ℝ) ^ γ) atTop (𝓝 L)) :
    ∀ᶠ k : ℕ in atTop, (L / 2) * (k : ℝ) ^ γ ≤ g k ∧ g k ≤ (2 * L) * (k : ℝ) ^ γ := by
  filter_upwards [eventually_ge_atTop 1,
    hlim.eventually (Ioo_mem_nhds (by linarith : L / 2 < L) (by linarith : L < 2 * L))]
    with k hk hmem
  have hpow := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hk) γ
  exact ⟨(le_div_iff₀ hpow).mp hmem.1.le, (div_le_iff₀ hpow).mp hmem.2.le⟩

private lemma rpow_sq {x : ℝ} (hx : 0 ≤ x) (a : ℝ) : (x ^ a) ^ 2 = x ^ (2 * a) := by
  rw [← Real.rpow_natCast (x ^ a) 2, ← Real.rpow_mul hx, Nat.cast_ofNat, mul_comm]

private lemma rpow_mul_eq {x : ℝ} (hx : 0 < x) {a b c : ℝ} (h : a + b = c) :
    x ^ a * x ^ b = x ^ c := by rw [← Real.rpow_add hx, h]

private lemma rpow_div_self_zero {x a b : ℝ} (hx : 0 < x) (h : a - b = 0) :
    x ^ a / x ^ b = 1 := by rw [← Real.rpow_sub hx, h, Real.rpow_zero]

private lemma sum_Icc_sub_eq (a : ℕ → ℝ) {K n : ℕ} (hKn : K ≤ n) :
    ∑ k ∈ Finset.Icc K n, (a (k + 1) - a k) = a (n + 1) - a K :=
  Nat.le_induction (by simp) (fun m _ ih ↦ by
    have hIcc : Finset.Icc K (m + 1) = insert (m + 1) (Finset.Icc K m) := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp), ih]; ring) n hKn

private lemma norm_add_three_sq_le_two_four {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (a b c : H) :
    ‖a + (b + c)‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 4 * ‖b‖ ^ 2 + 4 * ‖c‖ ^ 2 := by
  have h1 : ‖a + (b + c)‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b + c‖ ^ 2 := by
    linarith [norm_sub_sq_real a (b + c), norm_add_sq_real a (b + c), sq_nonneg ‖a - (b + c)‖]
  have h2 : ‖b + c‖ ^ 2 ≤ 2 * ‖b‖ ^ 2 + 2 * ‖c‖ ^ 2 := by
    linarith [norm_sub_sq_real b c, norm_add_sq_real b c, sq_nonneg ‖b - c‖]
  linarith

end Helpers

/-! ### 2. Unit-step limits for $a_k \equiv \alpha / 4$, $b_k = k^q$, $\lambda_k \equiv 1$ -/

section UnitStepCoefficients

private lemma tendsto_sec3Mu_unit_div (q : ℝ) :
    Tendsto (fun k : ℕ ↦ sec3Mu (fun j ↦ (j : ℝ) ^ q) 1 0 k / (k : ℝ) ^ (2 * q)) atTop (𝓝 2) := by
  simpa only [mul_one] using ((tendsto_natCast_sub_rpow_div_rpow 1 (2 * q)).const_mul 2).congr'
    ((eventually_ge_atTop 2).mono fun k hk ↦ by
      have hk1 : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      rw [sec3Mu_def, stepSeq_one_zero, mul_one, rpow_sq hk1.le, mul_div_assoc'])

private lemma tendsto_sec3Nu_unit {q p : ℝ} (hq1 : q < 1) (hp1 : 1 < p) (α c : ℝ) :
    Tendsto (sec3Nu (fun _ : ℕ ↦ α / 4) (fun j ↦ (j : ℝ) ^ q) α q c p) atTop
      (𝓝 ((α / 4) * (α - α / 4))) := by
  have hsum := ((tendsto_const_nhds (x := (α / 4) * (α - α / 4))).sub
    ((tendsto_natCast_rpow_sub_pred_zero hq1).const_mul (α / 4))).add
    (tendsto_const_mul_rpow_zero ((α / 4) * c) (by linarith : q - p < 0))
  simp only [mul_zero, sub_zero, add_zero] at hsum
  refine hsum.congr' ((eventually_ge_atTop 2).mono fun k hk ↦ ?_)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  rw [sec3Nu_def, alphaSeq_def, tikhSeq_def, Real.rpow_sub hk_pos]
  field_simp [natCast_rpow_ne_zero (by omega : 1 ≤ k) q,
    natCast_rpow_ne_zero (by omega : 1 ≤ k) p]; ring

private lemma tendsto_neg_sec3Sigma_unit_div {q p : ℝ} (hq1 : q < 1) (hp1 : 1 < p) (α c : ℝ) :
    Tendsto (fun k : ℕ ↦ -sec3Sigma (fun j ↦ (j : ℝ) ^ q) (fun _ : ℕ ↦ α / 4) α q c p 1 0 k /
      (k : ℝ) ^ (q - p)) atTop (𝓝 (c * (α - α / 4))) := by
  have hsum := (((tendsto_pred_diff_mul_rpow_zero (2 * q) (by linarith : q - 1 < 0)).const_mul
    c).add (tendsto_const_nhds (x := c * (α - α / 4)))).add
    (tendsto_const_mul_rpow_zero (c ^ 2) (by linarith : q - p < 0))
  simp only [mul_zero, zero_add, add_zero] at hsum
  refine hsum.congr' ((eventually_ge_atTop 2).mono fun k hk ↦ ?_)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hk1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  dsimp only; rw [sec3Sigma_def, alphaSeq_def, tikhSeq_def, stepSeq_one_zero, mul_one,
    rpow_sq hk_pos.le, rpow_sq hk1_pos.le]
  have hden := (Real.rpow_pos_of_pos hk_pos (q - p)).ne'
  have hk2q1 := (Real.rpow_pos_of_pos hk_pos (2 * q - 1)).ne'
  rw [eq_div_iff hden, add_mul, add_mul, show c * ((((k - 1 : ℕ) : ℝ) ^ (2 * q) -
      (k : ℝ) ^ (2 * q)) / (k : ℝ) ^ (2 * q - 1) * (k : ℝ) ^ (q - 1)) * (k : ℝ) ^ (q - p) =
      c * (((k - 1 : ℕ) : ℝ) ^ (2 * q) - (k : ℝ) ^ (2 * q)) * ((k : ℝ) ^ (q - 1) *
      (k : ℝ) ^ (q - p) / (k : ℝ) ^ (2 * q - 1)) by field_simp [hk2q1], ← Real.rpow_add hk_pos,
    ← Real.rpow_sub hk_pos, show q - 1 + (q - p) - (2 * q - 1) = -p by ring,
    Real.rpow_neg hk_pos.le, Real.rpow_sub hk_pos q p, ← rpow_sq hk_pos.le q]
  field_simp [natCast_rpow_ne_zero (by omega : 1 ≤ k) q,
    natCast_rpow_ne_zero (by omega : 1 ≤ k) p]; ring

private lemma tendsto_sec3M_unit_div {q : ℝ} (hq1 : q < 1) (α : ℝ) :
    Tendsto (fun k : ℕ ↦ sec3M (fun _ : ℕ ↦ α / 4) (fun j ↦ (j : ℝ) ^ q) 1 0 k / (k : ℝ) ^ q)
      atTop (𝓝 (2 * (α / 4))) := by
  have hsum := ((tendsto_natCast_sub_rpow_div_rpow 1 q).const_mul (2 * (α / 4))).add
    ((tendsto_natCast_pred2_sub_pred1_rpow_div (2 * q)).mul
      (tendsto_natCast_rpow_zero (by linarith : q - 1 < 0)) |>.const_mul 2)
  simp only [mul_zero, add_zero, mul_one] at hsum
  refine hsum.congr' ((eventually_ge_atTop 3).mono fun k hk ↦ ?_)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hk1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk2_pos : (0 : ℝ) < ((k - 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  dsimp only; rw [sec3M_def, stepSeq_one_zero, stepSeq_one_zero, mul_one, mul_one, mul_one,
    rpow_sq hk2_pos.le, rpow_sq hk1_pos.le]
  have hkq := (Real.rpow_pos_of_pos hk_pos q).ne'
  have hk2q1 := (Real.rpow_pos_of_pos hk_pos (2 * q - 1)).ne'
  rw [eq_div_iff hkq, add_mul, show 2 * (α / 4) * (((k - 1 : ℕ) : ℝ) ^ q / (k : ℝ) ^ q) *
      (k : ℝ) ^ q = 2 * (α / 4) * ((k - 1 : ℕ) : ℝ) ^ q by field_simp [hkq],
    show 2 * ((((k - 2 : ℕ) : ℝ) ^ (2 * q) - ((k - 1 : ℕ) : ℝ) ^ (2 * q)) /
      (k : ℝ) ^ (2 * q - 1) * (k : ℝ) ^ (q - 1)) * (k : ℝ) ^ q =
      2 * (((k - 2 : ℕ) : ℝ) ^ (2 * q) - ((k - 1 : ℕ) : ℝ) ^ (2 * q)) *
      ((k : ℝ) ^ (q - 1) * (k : ℝ) ^ q / (k : ℝ) ^ (2 * q - 1)) by field_simp [hk2q1],
    ← Real.rpow_add hk_pos, rpow_div_self_zero hk_pos (by ring), mul_one]; ring

private lemma tendsto_sec3N_unit_div {q p : ℝ} (hq1 : q < 1) (hpq : p < q + 1) (α c : ℝ) :
    Tendsto (fun k : ℕ ↦ sec3N (fun _ : ℕ ↦ α / 4) (fun j ↦ (j : ℝ) ^ q) α q c p
        (fun j ↦ (c / (2 * α)) / (j : ℝ) ^ (p - q)) k / (k : ℝ) ^ (q - p))
      atTop (𝓝 ((α / 4) * (c - (c / (2 * α)) * α))) := by
  set a : ℝ := α / 4; set s : ℝ := c / (2 * α)
  have ht1 := (tendsto_natCast_sub_rpow_div_rpow 1 (q - p)).const_mul (a * (c - s * α))
  have ht2 := ((tendsto_natCast_second_diff_pred_rpow_div q).mul
    (tendsto_natCast_rpow_zero (by linarith : p - 2 < 0))).const_mul a
  have ht3 := ((tendsto_natCast_sub_rpow_div_rpow 1 (q - p)).mul
    (tendsto_pred_diff_mul_rpow_zero q (by linarith : q - 1 < 0))).const_mul (-(a * s))
  have hsum := (ht1.add ht2).add ht3; simp only [mul_one, mul_zero, add_zero] at hsum
  refine hsum.congr' ((eventually_ge_atTop 3).mono fun k hk ↦ ?_)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hk1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  dsimp only; rw [sec3N_def, alphaSeq_def, alphaSeq_def, tikhSeq_def]
  have hden := (Real.rpow_pos_of_pos hk_pos (q - p)).ne'
  have hkq2 := (Real.rpow_pos_of_pos hk_pos (q - 2)).ne'
  have hkq1 := (Real.rpow_pos_of_pos hk_pos (q - 1)).ne'
  rw [eq_div_iff hden, add_mul, add_mul, show a * (c - s * α) * (((k - 1 : ℕ) : ℝ) ^ (q - p) /
      (k : ℝ) ^ (q - p)) * (k : ℝ) ^ (q - p) = a * (c - s * α) * ((k - 1 : ℕ) : ℝ) ^ (q - p)
      by field_simp [hden], show a * ((((k - 2 : ℕ) : ℝ) ^ q + (k : ℝ) ^ q - 2 *
      ((k - 1 : ℕ) : ℝ) ^ q) / (k : ℝ) ^ (q - 2) * (k : ℝ) ^ (p - 2)) * (k : ℝ) ^ (q - p) =
      a * (((k - 2 : ℕ) : ℝ) ^ q + (k : ℝ) ^ q - 2 * ((k - 1 : ℕ) : ℝ) ^ q) *
      ((k : ℝ) ^ (p - 2) * (k : ℝ) ^ (q - p) / (k : ℝ) ^ (q - 2)) by field_simp [hkq2],
    ← Real.rpow_add hk_pos, rpow_div_self_zero hk_pos (by ring), mul_one,
    show -(a * s) * (((k - 1 : ℕ) : ℝ) ^ (q - p) / (k : ℝ) ^ (q - p) * ((((k - 1 : ℕ) : ℝ) ^ q -
      (k : ℝ) ^ q) / (k : ℝ) ^ (q - 1) * (k : ℝ) ^ (q - 1))) * (k : ℝ) ^ (q - p) = -(a * s) *
      ((k - 1 : ℕ) : ℝ) ^ (q - p) * (((k - 1 : ℕ) : ℝ) ^ q - (k : ℝ) ^ q) * ((k : ℝ) ^ (q - 1) *
      (k : ℝ) ^ (q - p) / ((k : ℝ) ^ (q - p) * (k : ℝ) ^ (q - 1))) by field_simp [hden, hkq1],
    mul_comm ((k : ℝ) ^ (q - 1)), div_self (mul_ne_zero hden hkq1), mul_one,
    Real.rpow_sub hk1_pos, Real.rpow_sub hk1_pos]
  field_simp [natCast_rpow_ne_zero (by omega : 1 ≤ k) q, (Real.rpow_pos_of_pos hk1_pos q).ne',
    (Real.rpow_pos_of_pos hk1_pos p).ne', (Real.rpow_pos_of_pos hk1_pos (p - q)).ne']; ring

private lemma tendsto_sec3Eta_unit_div {q p : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hp1 : 1 < p)
    (α c : ℝ) :
    Tendsto (fun k : ℕ ↦ sec3Eta (fun _ : ℕ ↦ α / 4) (fun j ↦ (j : ℝ) ^ q) α q c p k /
      (k : ℝ) ^ q) atTop (𝓝 α) := by
  set a : ℝ := α / 4
  have h1 := (tendsto_const_nhds (x := 2 * α - a)).sub
    ((tendsto_natCast_sub_rpow_div_rpow 1 q).const_mul (3 * a))
  have h2 := (tendsto_pred_diff_mul_rpow_zero (2 * q) (by linarith : q - 1 < 0)).add
    (tendsto_const_mul_rpow_zero (α * a - α ^ 2) (by linarith : -q < 0))
  have h3 := (tendsto_const_mul_rpow_zero c (by linarith : q - p < 0)).sub
    (tendsto_const_mul_rpow_zero (α * c) (by linarith : -p < 0))
  have hsum := (h1.add h2).add h3; simp only [mul_one, add_zero, sub_zero] at hsum
  rw [show 2 * α - a - 3 * a = α by dsimp only [a]; ring] at hsum
  refine hsum.congr' ((eventually_ge_atTop 2).mono fun k hk ↦ ?_)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hk1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  dsimp only; rw [sec3Eta_def, alphaSeq_def, tikhSeq_def, rpow_sq hk_pos.le, rpow_sq hk1_pos.le]
  have hkq := natCast_rpow_ne_zero (by omega : 1 ≤ k) q
  have hk2q1 := (Real.rpow_pos_of_pos hk_pos (2 * q - 1)).ne'
  rw [eq_div_iff hkq, add_mul, add_mul, add_mul, sub_mul, sub_mul,
    show 3 * a * (((k - 1 : ℕ) : ℝ) ^ q / (k : ℝ) ^ q) * (k : ℝ) ^ q =
      3 * a * ((k - 1 : ℕ) : ℝ) ^ q by field_simp [hkq],
    show ((((k - 1 : ℕ) : ℝ) ^ (2 * q) - (k : ℝ) ^ (2 * q)) / (k : ℝ) ^ (2 * q - 1) *
      (k : ℝ) ^ (q - 1)) * (k : ℝ) ^ q = (((k - 1 : ℕ) : ℝ) ^ (2 * q) - (k : ℝ) ^ (2 * q)) *
      ((k : ℝ) ^ (q - 1) * (k : ℝ) ^ q / (k : ℝ) ^ (2 * q - 1)) by field_simp [hk2q1],
    ← Real.rpow_add hk_pos, rpow_div_self_zero hk_pos (by ring), mul_one, Real.rpow_neg hk_pos.le,
    Real.rpow_neg hk_pos.le, Real.rpow_sub hk_pos q p, ← rpow_sq hk_pos.le q]
  field_simp [hkq, natCast_rpow_ne_zero (by omega : 1 ≤ k) p]; ring

private lemma tendsto_sec3Xi_unit_div (q : ℝ) :
    Tendsto (fun k : ℕ ↦ sec3Xi (fun j ↦ (j : ℝ) ^ q) 1 0 k / (k : ℝ) ^ (2 * q)) atTop (𝓝 1) :=
  (tendsto_natCast_sub_rpow_div_rpow 1 (2 * q)).congr' ((eventually_ge_atTop 2).mono fun k hk ↦ by
    have hk1 : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    dsimp only; rw [sec3Xi_def, stepSeq_one_zero, one_pow, mul_one, rpow_sq hk1.le])

private lemma tendsto_sec3T_unit_div {q p : ℝ} (hq0 : 0 < q) (hp1 : 1 < p) (α c : ℝ) :
    Tendsto (fun k : ℕ ↦ sec3T (fun _ : ℕ ↦ α / 4) (fun j ↦ (j : ℝ) ^ q) α q c p 1 0 k /
      (k : ℝ) ^ (2 * q - p - 1)) atTop (𝓝 (c * p)) := by
  have ht1 := (tendsto_natCast_pred_sub_rpow_div (2 * q - p)).const_mul c
  have ht2 := ((tendsto_natCast_sub_rpow_div_rpow 1 (-p)).const_mul c).mul
    (tendsto_natCast_pred2_sub_pred1_rpow_div (2 * q))
  have ht3 := (tendsto_pred_diff_mul_rpow_zero (q - p) (by linarith : -q < 0)).const_mul (α * c)
  have ht4 := ((tendsto_natCast_sub_rpow_div_rpow 1 (2 * q - 2 * p)).mul
    (tendsto_natCast_rpow_zero (by linarith : 1 - p < 0))).const_mul (c ^ 2)
  have hsum := ((ht1.sub ht2).sub ht3).sub ht4; simp only [mul_one, mul_zero, sub_zero] at hsum
  rw [show c * -(2 * q - p) - c * -(2 * q) = c * p by ring] at hsum
  refine hsum.congr' ((eventually_ge_atTop 3).mono fun k hk ↦ ?_)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hk1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk2_pos : (0 : ℝ) < ((k - 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  dsimp only; simp only [sec3T_def, alphaSeq_def, tikhSeq_def, stepSeq_one_zero, mul_one,
    rpow_sq hk_pos.le, rpow_sq hk1_pos.le, rpow_sq hk2_pos.le]
  have hden := (Real.rpow_pos_of_pos hk_pos (2 * q - p - 1)).ne'
  have hkp_neg := (Real.rpow_pos_of_pos hk_pos (-p)).ne'
  have hk2q1 := (Real.rpow_pos_of_pos hk_pos (2 * q - 1)).ne'
  have hkqp1 := (Real.rpow_pos_of_pos hk_pos (q - p - 1)).ne'
  have hk2q2p := (Real.rpow_pos_of_pos hk_pos (2 * q - 2 * p)).ne'
  rw [eq_div_iff hden, sub_mul, sub_mul, sub_mul, show c * ((((k - 1 : ℕ) : ℝ) ^ (2 * q - p) -
      (k : ℝ) ^ (2 * q - p)) / (k : ℝ) ^ (2 * q - p - 1)) * (k : ℝ) ^ (2 * q - p - 1) =
      c * (((k - 1 : ℕ) : ℝ) ^ (2 * q - p) - (k : ℝ) ^ (2 * q - p)) by field_simp [hden],
    show c * (((k - 1 : ℕ) : ℝ) ^ (-p) / (k : ℝ) ^ (-p)) * ((((k - 2 : ℕ) : ℝ) ^ (2 * q) -
      ((k - 1 : ℕ) : ℝ) ^ (2 * q)) / (k : ℝ) ^ (2 * q - 1)) * (k : ℝ) ^ (2 * q - p - 1) =
      c * ((k - 1 : ℕ) : ℝ) ^ (-p) * (((k - 2 : ℕ) : ℝ) ^ (2 * q) -
      ((k - 1 : ℕ) : ℝ) ^ (2 * q)) * ((k : ℝ) ^ (2 * q - p - 1) / ((k : ℝ) ^ (-p) *
      (k : ℝ) ^ (2 * q - 1))) by field_simp [hkp_neg, hk2q1], ← Real.rpow_add hk_pos,
    rpow_div_self_zero hk_pos (by ring), mul_one, show α * c * ((((k - 1 : ℕ) : ℝ) ^ (q - p) -
      (k : ℝ) ^ (q - p)) / (k : ℝ) ^ (q - p - 1) * (k : ℝ) ^ (-q)) * (k : ℝ) ^ (2 * q - p - 1) =
      α * c * (((k - 1 : ℕ) : ℝ) ^ (q - p) - (k : ℝ) ^ (q - p)) * ((k : ℝ) ^ (-q) *
      (k : ℝ) ^ (2 * q - p - 1) / (k : ℝ) ^ (q - p - 1)) by field_simp [hkqp1],
    ← Real.rpow_add hk_pos, rpow_div_self_zero hk_pos (by ring), mul_one,
    show c ^ 2 * (((k - 1 : ℕ) : ℝ) ^ (2 * q - 2 * p) / (k : ℝ) ^ (2 * q - 2 * p) *
      (k : ℝ) ^ (1 - p)) * (k : ℝ) ^ (2 * q - p - 1) = c ^ 2 * ((k - 1 : ℕ) : ℝ) ^ (2 * q - 2 * p) *
      ((k : ℝ) ^ (1 - p) * (k : ℝ) ^ (2 * q - p - 1) / (k : ℝ) ^ (2 * q - 2 * p))
      by field_simp [hk2q2p], ← Real.rpow_add hk_pos, rpow_div_self_zero hk_pos (by ring),
    mul_one, Real.rpow_sub hk1_pos (2 * q) p, Real.rpow_sub hk_pos (2 * q) p,
    Real.rpow_sub hk1_pos q p, Real.rpow_sub hk_pos q p,
    Real.rpow_sub hk1_pos (2 * q) (2 * p), Real.rpow_neg hk1_pos.le,
    ← rpow_sq hk1_pos.le q, ← rpow_sq hk_pos.le q, ← rpow_sq hk1_pos.le p]
  field_simp [natCast_rpow_ne_zero (by omega : 1 ≤ k) q,
    natCast_rpow_ne_zero (by omega : 1 ≤ k) p, (Real.rpow_pos_of_pos hk1_pos q).ne',
    (Real.rpow_pos_of_pos hk1_pos p).ne']; ring

private lemma tendsto_ab_diff_unit {q : ℝ} (hq1 : q < 1) (α : ℝ) :
    Tendsto (fun k : ℕ ↦ (α / 4) * ((k - 1 : ℕ) : ℝ) ^ q -
      alphaSeq α q k * (α / 4) * (k : ℝ) ^ q) atTop (𝓝 ((α / 4) * α)) := by
  have hlim := (tendsto_const_nhds (x := (α / 4) * α)).sub
    ((tendsto_natCast_rpow_sub_pred_zero hq1).const_mul (α / 4))
  rw [mul_zero, sub_zero] at hlim
  refine hlim.congr' ((eventually_ge_atTop 2).mono fun k hk ↦ ?_)
  dsimp only; rw [alphaSeq_def]; field_simp [natCast_rpow_ne_zero (by omega : 1 ≤ k) q]; ring

private lemma tendsto_b_sq_tikh_diff_div (q p c : ℝ) :
    Tendsto (fun k : ℕ ↦ (((k - 1 : ℕ) : ℝ) ^ q) ^ 2 * (tikhSeq c p (k - 1) - tikhSeq c p k) /
      (k : ℝ) ^ (2 * q - p - 1)) atTop (𝓝 (c * p)) := by
  have hlim := ((tendsto_natCast_sub_rpow_div_rpow 1 (2 * q)).const_mul c).mul
    (tendsto_natCast_pred_sub_rpow_div (-p))
  rw [mul_one, show c * -(-p) = c * p by ring] at hlim
  refine hlim.congr' ((eventually_ge_atTop 2).mono fun k hk ↦ ?_)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hk1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  dsimp only; rw [tikhSeq_def, tikhSeq_def, rpow_sq hk1_pos.le,
    Real.rpow_neg hk1_pos.le, Real.rpow_neg hk_pos.le]
  have hden := (Real.rpow_pos_of_pos hk_pos (2 * q - p - 1)).ne'
  have hk2q := (Real.rpow_pos_of_pos hk_pos (2 * q)).ne'
  have hkp1 := (Real.rpow_pos_of_pos hk_pos (-p - 1)).ne'
  have hid := rpow_mul_eq hk_pos (by ring : (2 * q) + (-p - 1) = 2 * q - p - 1)
  have hnum : c * ((k - 1 : ℕ) : ℝ) ^ (2 * q) * ((((k - 1 : ℕ) : ℝ) ^ p)⁻¹ - ((k : ℝ) ^ p)⁻¹) =
      c * (((k - 1 : ℕ) : ℝ) ^ (2 * q) / (k : ℝ) ^ (2 * q)) *
        (((((k - 1 : ℕ) : ℝ) ^ p)⁻¹ - ((k : ℝ) ^ p)⁻¹) / (k : ℝ) ^ (-p - 1)) *
        (k : ℝ) ^ (2 * q - p - 1) := by
    rw [← hid]; field_simp [hden, hk2q, hkp1]
  rw [eq_div_iff hden, ← hnum]; ring

private lemma sec3S_unit_isBigO {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {f : H → EReal} (hf : VariationalAnalysis.IsProperPotential f)
    (hconv : Convex ℝ {p : H × ℝ | f p.1 ≤ p.2}) (hlsc : LowerSemicontinuous f)
    (hne : {x : H | IsMinOn f Set.univ x}.Nonempty) {q p : ℝ} (α : ℝ) {c : ℝ} (hq1 : q < 1)
    (hp1 : 1 < p) (hc : 0 < c) :
    sec3S f (fun _ : ℕ ↦ α / 4) (fun j ↦ (j : ℝ) ^ q) α q c p
        (fun j ↦ (c / (2 * α)) / (j : ℝ) ^ (p - q)) =O[atTop]
      fun k : ℕ ↦ (k : ℝ) ^ (max (p - q - 2) (q - 2)) := by
  set a : ℝ := α / 4; set s : ℝ := c / (2 * α)
  set aSeq : ℕ → ℝ := fun _ ↦ a; set bSeq : ℕ → ℝ := fun j ↦ (j : ℝ) ^ q
  set sSeq : ℕ → ℝ := fun j ↦ s / (j : ℝ) ^ (p - q)
  have hs_inv : (fun k : ℕ ↦ 1 + (sSeq (k - 1))⁻¹) =O[atTop] fun k : ℕ ↦ (k : ℝ) ^ (p - q) := by
    have h1 : (fun _ : ℕ ↦ (1 : ℝ)) =O[atTop] fun k : ℕ ↦ (k : ℝ) ^ (p - q) :=
      Asymptotics.isBigO_iff.mpr ⟨1, (eventually_ge_atTop 1).mono fun k hk ↦ by
        rw [norm_one, one_mul, Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg k) _)]
        exact Real.one_le_rpow (Nat.one_le_cast.mpr hk) (by linarith)⟩
    have h2 := ((isBigO_natCast_sub_rpow 1 (p - q)).const_mul_left s⁻¹).congr_left fun k ↦ by
      rw [← div_eq_inv_mul]
    exact (h1.add h2).congr_left fun k ↦ by dsimp only [sSeq]; rw [inv_div]
  have hab_diff : (fun k : ℕ ↦ aSeq (k - 1) * bSeq (k - 1) - alphaSeq α q k * aSeq k * bSeq k)
      =O[atTop] fun _ : ℕ ↦ (1 : ℝ) := (tendsto_ab_diff_unit hq1 α).isBigO_one ℝ
  have hterm1 : (fun k : ℕ ↦ (1 + (sSeq (k - 1))⁻¹) * (aSeq (k - 1) * bSeq (k - 1) -
      alphaSeq α q k * aSeq k * bSeq k)) =O[atTop] fun k : ℕ ↦ (k : ℝ) ^ (p - q) := by
    simpa only [mul_one] using hs_inv.mul hab_diff
  have hterm2 : (fun k : ℕ ↦ aSeq (k - 1) * bSeq (k - 1) / 2) =O[atTop]
      fun k : ℕ ↦ (k : ℝ) ^ q := ((isBigO_natCast_sub_rpow 1 q).const_mul_left (a / 2)).congr_left
    fun k ↦ by dsimp only [aSeq, bSeq]; ring
  have hcoeff := (hterm1.trans (isBigO_natCast_rpow_of_le (le_max_left (p - q) q))).add
    (hterm2.trans (isBigO_natCast_rpow_of_le (le_max_right (p - q) q)))
  have hox_sq : (fun k : ℕ ↦ ‖VariationalAnalysis.tikhonovMin f (tikhSeq c p k) -
      VariationalAnalysis.tikhonovMin f (tikhSeq c p (k - 1))‖ ^ 2) =O[atTop]
      fun k : ℕ ↦ (k : ℝ) ^ (-2 : ℝ) :=
    ((tikhonovMin_tikhSeq_sub_pred_isBigO hf hconv hlsc hc (by linarith) hne).norm_left.pow
      2).congr' EventuallyEq.rfl ((eventually_ge_atTop 1).mono fun k hk ↦ by
        have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk; dsimp only [Pi.pow_apply]
        rw [inv_pow, ← Real.rpow_natCast (k : ℝ) 2, Nat.cast_ofNat, ← Real.rpow_neg hk_pos.le])
  refine ((hcoeff.mul hox_sq).trans (Asymptotics.isBigO_iff.mpr ⟨1, (eventually_ge_atTop 1).mono
    fun k hk ↦ ?_⟩)).congr_left fun k ↦ (sec3S_def f aSeq bSeq α q c p sSeq k).symm
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  rw [one_mul, Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hk_pos.le _)
      (Real.rpow_nonneg hk_pos.le _)), Real.norm_of_nonneg (Real.rpow_nonneg hk_pos.le _),
    ← Real.rpow_add hk_pos, ← max_add_add_right,
    show p - q + -2 = p - q - 2 by ring, show q + -2 = q - 2 by ring]

end UnitStepCoefficients

/-! ### 3. Reduced energy, integrating-factor decay, and shared rate extraction -/

section UnitStepEnergy

private noncomputable def sec3E {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f : H → EReal) (α q c p : ℝ) (x₀ x₁ : H) (k : ℕ) : ℝ :=
  let x := piatrSeq f α q c p 1 0 x₀ x₁
  let u := sdiSubgrad f α q c p 1 0 x
  sec3Energy f (fun _ ↦ α / 4) (fun j ↦ (j : ℝ) ^ q) α q c p 1 0 x u k -
    sec3Sigma (fun j ↦ (j : ℝ) ^ q) (fun _ ↦ α / 4) α q c p 1 0 (k - 1) * ‖x (k - 1)‖ ^ 2

private lemma sec3E_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f : H → EReal) (α q c p : ℝ) (x₀ x₁ : H) (k : ℕ) :
    sec3E f α q c p x₀ x₁ k =
      sec3Mu (fun j ↦ (j : ℝ) ^ q) 1 0 (k - 1) *
          ((VariationalAnalysis.tikhonovFunc f (tikhSeq c p (k - 1))
              (piatrSeq f α q c p 1 0 x₀ x₁ (k - 1))).toReal -
            (VariationalAnalysis.tikhonovFunc f (tikhSeq c p (k - 1))
              (VariationalAnalysis.tikhonovMin f (tikhSeq c p (k - 1)))).toReal) +
        sec3V f (fun _ ↦ α / 4) (fun j ↦ (j : ℝ) ^ q) c p 1 0
          (piatrSeq f α q c p 1 0 x₀ x₁)
          (sdiSubgrad f α q c p 1 0 (piatrSeq f α q c p 1 0 x₀ x₁)) k +
        sec3Nu (fun _ ↦ α / 4) (fun j ↦ (j : ℝ) ^ q) α q c p (k - 1) *
          ‖piatrSeq f α q c p 1 0 x₀ x₁ (k - 1) -
            VariationalAnalysis.tikhonovMin f (tikhSeq c p (k - 1))‖ ^ 2 := by
  dsimp only [sec3E]; rw [sec3Energy_def]; ring

private lemma sec3E_component_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {f : H → EReal} (hf : VariationalAnalysis.IsProperPotential f)
    (hconv : Convex ℝ {p : H × ℝ | f p.1 ≤ p.2}) (hlsc : LowerSemicontinuous f)
    {xStar : H} (hxStar : IsMinOn f Set.univ xStar) {α q c p : ℝ} (hc : 0 < c)
    (x₀ x₁ : H) {n : ℕ} (hn : 2 ≤ n) (hμ : 0 ≤ sec3Mu (fun j ↦ (j : ℝ) ^ q) 1 0 n)
    (hν : 0 ≤ sec3Nu (fun _ : ℕ ↦ α / 4) (fun j ↦ (j : ℝ) ^ q) α q c p n) :
    let x := piatrSeq f α q c p 1 0 x₀ x₁
    let u := sdiSubgrad f α q c p 1 0 x
    let ox := VariationalAnalysis.tikhonovMin f (tikhSeq c p n)
    let fT := VariationalAnalysis.tikhonovFunc f (tikhSeq c p n)
    0 ≤ sec3E f α q c p x₀ x₁ (n + 1) ∧
      sec3Mu (fun j ↦ (j : ℝ) ^ q) 1 0 n * ((fT (x n)).toReal - (fT ox).toReal) ≤
        sec3E f α q c p x₀ x₁ (n + 1) ∧
      sec3V f (fun _ ↦ α / 4) (fun j ↦ (j : ℝ) ^ q) c p 1 0 x u (n + 1) ≤
        sec3E f α q c p x₀ x₁ (n + 1) ∧
      sec3Nu (fun _ : ℕ ↦ α / 4) (fun j ↦ (j : ℝ) ^ q) α q c p n * ‖x n - ox‖ ^ 2 ≤
        sec3E f α q c p x₀ x₁ (n + 1) := by
  have hgap := tikhonovFunc_gap_nonneg hf hconv hlsc hxStar α q hc p zero_lt_one 0 x₀ x₁ hn
  have h1 := mul_nonneg hμ hgap
  have h2 := sec3V_nonneg f (fun _ ↦ α / 4) (fun j ↦ (j : ℝ) ^ q) c p 1 0
    (piatrSeq f α q c p 1 0 x₀ x₁) (sdiSubgrad f α q c p 1 0 (piatrSeq f α q c p 1 0 x₀ x₁))
    (n + 1)
  have h3 := mul_nonneg hν (sq_nonneg ‖piatrSeq f α q c p 1 0 x₀ x₁ n -
    VariationalAnalysis.tikhonovMin f (tikhSeq c p n)‖)
  have he := sec3E_eq f α q c p x₀ x₁ (n + 1); rw [Nat.add_one_sub_one] at he
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

private lemma sec3E_diss_lower {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {f : H → EReal} (hf : VariationalAnalysis.IsProperPotential f)
    (hconv : Convex ℝ {p : H × ℝ | f p.1 ≤ p.2}) (hlsc : LowerSemicontinuous f)
    {xStar : H} (hxStar : IsMinOn f Set.univ xStar) {α q c p : ℝ} (hα : 0 < α)
    (hq0 : 0 < q) (hc : 0 < c) (x₀ x₁ : H) {k : ℕ} (hk : 3 ≤ k)
    {H_p c_m c_n c_eta C_nu : ℝ} (hH_p : 0 < H_p) (hc_m : 0 < c_m) (hc_n : 0 < c_n)
    (hc_eta : 0 < c_eta) (hH_cm : 2 * H_p ≤ c_m)
    (hH_cn : H_p * (C_nu + 2 * (α / 4) ^ 2) ≤ c_n) (hH_eta : 4 * H_p ≤ c_eta) (hH_1 : 4 * H_p ≤ 1)
    (hmu_1 : (k - 1 : ℕ) ^ (2 * q) ≤ sec3Mu (fun j ↦ (j : ℝ) ^ q) 1 0 (k - 1) ∧
      sec3Mu (fun j ↦ (j : ℝ) ^ q) 1 0 (k - 1) ≤ 2 * (k : ℝ) ^ (2 * q))
    (hnu_1 : 0 ≤ sec3Nu (fun _ ↦ α / 4) (fun j ↦ (j : ℝ) ^ q) α q c p (k - 1) ∧
      sec3Nu (fun _ ↦ α / 4) (fun j ↦ (j : ℝ) ^ q) α q c p (k - 1) ≤ C_nu)
    (hm_k : c_m * (k : ℝ) ^ q ≤ sec3M (fun _ ↦ α / 4) (fun j ↦ (j : ℝ) ^ q) 1 0 k)
    (hn_k : c_n * (k : ℝ) ^ (q - p) ≤ sec3N (fun _ ↦ α / 4) (fun j ↦ (j : ℝ) ^ q) α q c p
      (fun j ↦ c / (2 * α) / (j : ℝ) ^ (p - q)) k)
    (heta_k : c_eta * (k : ℝ) ^ q ≤ sec3Eta (fun _ ↦ α / 4) (fun j ↦ (j : ℝ) ^ q) α q c p k) :
    let x := piatrSeq f α q c p 1 0 x₀ x₁
    let u := sdiSubgrad f α q c p 1 0 x
    let ox := fun j : ℕ ↦ VariationalAnalysis.tikhonovMin f (tikhSeq c p j)
    let fT := fun j : ℕ ↦ VariationalAnalysis.tikhonovFunc f (tikhSeq c p j)
    let β := max q (p - q)
    0 ≤ sec3E f α q c p x₀ x₁ k ∧ (H_p / (k : ℝ) ^ β) * sec3E f α q c p x₀ x₁ k ≤
      sec3Xi (fun j ↦ (j : ℝ) ^ q) 1 0 k * ‖u k‖ ^ 2 +
        sec3M (fun _ ↦ α / 4) (fun j ↦ (j : ℝ) ^ q) 1 0 k *
          ((fT (k - 1) (x (k - 1))).toReal - (fT (k - 1) (ox (k - 1))).toReal) +
        sec3N (fun _ ↦ α / 4) (fun j ↦ (j : ℝ) ^ q) α q c p
          (fun j ↦ c / (2 * α) / (j : ℝ) ^ (p - q)) k * ‖x (k - 1) - ox (k - 1)‖ ^ 2 +
        sec3Eta (fun _ ↦ α / 4) (fun j ↦ (j : ℝ) ^ q) α q c p k * ‖x k - x (k - 1)‖ ^ 2 := by
  intro x u ox fT β
  set a : ℝ := α / 4; set aSeq : ℕ → ℝ := fun _ ↦ a; set bSeq : ℕ → ℝ := fun j ↦ (j : ℝ) ^ q
  set sSeq : ℕ → ℝ := fun j ↦ c / (2 * α) / (j : ℝ) ^ (p - q)
  have ha_pos : 0 < a := by positivity
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hk1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hkβ_pos : 0 < (k : ℝ) ^ β := Real.rpow_pos_of_pos hk_pos β
  have hkβ_ge1 : (1 : ℝ) ≤ (k : ℝ) ^ β :=
    Real.one_le_rpow (Nat.one_le_cast.mpr (by omega)) (lt_max_of_lt_left hq0).le
  have hgap := tikhonovFunc_gap_nonneg hf hconv hlsc hxStar α q hc p zero_lt_one 0 x₀ x₁
    (by omega : 2 ≤ k - 1)
  have he_eq := sec3E_eq f α q c p x₀ x₁ k
  have he_nn : 0 ≤ sec3E f α q c p x₀ x₁ k := by
    rw [he_eq]; exact add_nonneg (add_nonneg (mul_nonneg (le_trans (Real.rpow_nonneg hk1_pos.le _)
      hmu_1.1) hgap) (sq_nonneg _)) (mul_nonneg hnu_1.1 (sq_nonneg _))
  have h2qβ : (k : ℝ) ^ (2 * q) / (k : ℝ) ^ β ≤ (k : ℝ) ^ q := by
    rw [← Real.rpow_sub hk_pos]
    exact Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr (by omega))
      (by dsimp only [β]; linarith only [le_max_left q (p - q)])
  have hpqβ : ((k : ℝ) ^ β)⁻¹ ≤ (k : ℝ) ^ (q - p) := by
    rw [← Real.rpow_neg hk_pos.le]
    exact Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr (by omega))
      (by dsimp only [β]; linarith only [le_max_right q (p - q)])
  have hp1 : (H_p / (k : ℝ) ^ β) * (sec3Mu bSeq 1 0 (k - 1) * ((fT (k - 1) (x (k - 1))).toReal -
      (fT (k - 1) (ox (k - 1))).toReal)) ≤ sec3M aSeq bSeq 1 0 k *
      ((fT (k - 1) (x (k - 1))).toReal - (fT (k - 1) (ox (k - 1))).toReal) := by
    have hc1 : (H_p / (k : ℝ) ^ β) * sec3Mu bSeq 1 0 (k - 1) ≤ sec3M aSeq bSeq 1 0 k := calc
      _ ≤ (H_p / (k : ℝ) ^ β) * (2 * (k : ℝ) ^ (2 * q)) :=
          mul_le_mul_of_nonneg_left hmu_1.2 (div_nonneg hH_p.le hkβ_pos.le)
      _ = (2 * H_p) * ((k : ℝ) ^ (2 * q) / (k : ℝ) ^ β) := by ring
      _ ≤ c_m * (k : ℝ) ^ q :=
          mul_le_mul hH_cm h2qβ (div_nonneg (Real.rpow_nonneg hk_pos.le _) hkβ_pos.le) hc_m.le
      _ ≤ _ := hm_k
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hc1 hgap
  have hp2 : (H_p / (k : ℝ) ^ β) * (sec3Nu aSeq bSeq α q c p (k - 1) *
      ‖x (k - 1) - ox (k - 1)‖ ^ 2) + (H_p / (k : ℝ) ^ β) * (2 * a ^ 2 *
      ‖x (k - 1) - ox (k - 1)‖ ^ 2) ≤ sec3N aSeq bSeq α q c p sSeq k *
      ‖x (k - 1) - ox (k - 1)‖ ^ 2 := by
    have hc2 : (H_p / (k : ℝ) ^ β) * sec3Nu aSeq bSeq α q c p (k - 1) +
        (H_p / (k : ℝ) ^ β) * (2 * a ^ 2) ≤ sec3N aSeq bSeq α q c p sSeq k := calc
      _ ≤ (H_p / (k : ℝ) ^ β) * C_nu + (H_p / (k : ℝ) ^ β) * (2 * a ^ 2) := by gcongr; exact hnu_1.2
      _ = (H_p * (C_nu + 2 * a ^ 2)) * ((k : ℝ) ^ β)⁻¹ := by ring
      _ ≤ c_n * (k : ℝ) ^ (q - p) := mul_le_mul hH_cn hpqβ (inv_nonneg.mpr hkβ_pos.le) hc_n.le
      _ ≤ _ := hn_k
    linarith only [mul_le_mul_of_nonneg_right hc2 (sq_nonneg ‖x (k - 1) - ox (k - 1)‖)]
  have hp3 : (H_p / (k : ℝ) ^ β) * (4 * ((k - 1 : ℕ) : ℝ) ^ (2 * q) * ‖x k - x (k - 1)‖ ^ 2) ≤
      sec3Eta aSeq bSeq α q c p k * ‖x k - x (k - 1)‖ ^ 2 := by
    have hk_sub_le : ((k - 1 : ℕ) : ℝ) ^ (2 * q) ≤ (k : ℝ) ^ (2 * q) :=
      Real.rpow_le_rpow hk1_pos.le (by exact_mod_cast Nat.sub_le k 1) (by positivity)
    have hc3 : (H_p / (k : ℝ) ^ β) * (4 * ((k - 1 : ℕ) : ℝ) ^ (2 * q)) ≤
        sec3Eta aSeq bSeq α q c p k := calc
      _ ≤ (H_p / (k : ℝ) ^ β) * (4 * (k : ℝ) ^ (2 * q)) := by gcongr
      _ = (4 * H_p) * ((k : ℝ) ^ (2 * q) / (k : ℝ) ^ β) := by ring
      _ ≤ c_eta * (k : ℝ) ^ q :=
          mul_le_mul hH_eta h2qβ (div_nonneg (Real.rpow_nonneg hk_pos.le _) hkβ_pos.le) hc_eta.le
      _ ≤ _ := heta_k
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hc3 (sq_nonneg ‖x k - x (k - 1)‖)
  have hp4 : (H_p / (k : ℝ) ^ β) * (4 * ((k - 1 : ℕ) : ℝ) ^ (2 * q) * ‖u k‖ ^ 2) ≤
      sec3Xi bSeq 1 0 k * ‖u k‖ ^ 2 := by
    rw [sec3Xi_def, stepSeq_one_zero, one_pow, mul_one, rpow_sq hk1_pos.le]
    have hdiv_le : H_p / (k : ℝ) ^ β ≤ H_p := div_le_self hH_p.le hkβ_ge1
    have hc4 : (H_p / (k : ℝ) ^ β) * (4 * ((k - 1 : ℕ) : ℝ) ^ (2 * q)) ≤
        ((k - 1 : ℕ) : ℝ) ^ (2 * q) := by
      rw [show (H_p / (k : ℝ) ^ β) * (4 * ((k - 1 : ℕ) : ℝ) ^ (2 * q)) =
        (4 * (H_p / (k : ℝ) ^ β)) * ((k - 1 : ℕ) : ℝ) ^ (2 * q) by ring]
      exact (mul_le_mul_of_nonneg_right (by linarith only [hdiv_le, hH_1])
        (Real.rpow_nonneg hk1_pos.le _)).trans_eq (one_mul _)
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hc4 (sq_nonneg ‖u k‖)
  have hV_le : sec3V f aSeq bSeq c p 1 0 x u k ≤ 2 * a ^ 2 * ‖x (k - 1) - ox (k - 1)‖ ^ 2 +
      4 * ((k - 1 : ℕ) : ℝ) ^ (2 * q) * ‖x k - x (k - 1)‖ ^ 2 +
      4 * ((k - 1 : ℕ) : ℝ) ^ (2 * q) * ‖u k‖ ^ 2 := by
    rw [sec3V_def, stepSeq_one_zero, one_smul]
    rw [show aSeq (k - 1) • (x (k - 1) - ox (k - 1)) + bSeq (k - 1) • (x k - x (k - 1) + u k) =
        a • (x (k - 1) - ox (k - 1)) + (((k - 1 : ℕ) : ℝ) ^ q • (x k - x (k - 1)) +
          ((k - 1 : ℕ) : ℝ) ^ q • u k) by dsimp only [aSeq, bSeq]; module]
    have h3 := norm_add_three_sq_le_two_four (a • (x (k - 1) - ox (k - 1)))
      (((k - 1 : ℕ) : ℝ) ^ q • (x k - x (k - 1))) (((k - 1 : ℕ) : ℝ) ^ q • u k)
    rw [norm_smul, norm_smul, norm_smul, Real.norm_of_nonneg ha_pos.le,
      Real.norm_of_nonneg (Real.rpow_nonneg hk1_pos.le q), mul_pow, mul_pow, mul_pow,
      rpow_sq hk1_pos.le] at h3
    simpa only [mul_assoc] using h3
  have hH_V := mul_le_mul_of_nonneg_left hV_le (div_nonneg hH_p.le hkβ_pos.le)
  refine ⟨he_nn, ?_⟩; rw [he_eq]
  change (H_p / (k : ℝ) ^ β) * (sec3Mu bSeq 1 0 (k - 1) * ((fT (k - 1) (x (k - 1))).toReal -
      (fT (k - 1) (ox (k - 1))).toReal) + sec3V f aSeq bSeq c p 1 0 x u k +
    sec3Nu aSeq bSeq α q c p (k - 1) * ‖x (k - 1) - ox (k - 1)‖ ^ 2) ≤ _
  linarith only [hH_V, hp1, hp2, hp3, hp4]

private lemma sec3E_unit_master {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {f : H → EReal} (hf : VariationalAnalysis.IsProperPotential f)
    (hconv : Convex ℝ {p : H × ℝ | f p.1 ≤ p.2}) (hlsc : LowerSemicontinuous f)
    {xStar : H} (hxStar : IsMinOn f Set.univ xStar) {α q c p : ℝ} (hα : 0 < α)
    (hq0 : 0 < q) (hq1 : q < 1) (hc : 0 < c) (hp1 : 1 < p) (hpq : p < q + 1) (x₀ x₁ : H) :
    let x := piatrSeq f α q c p 1 0 x₀ x₁
    let u := sdiSubgrad f α q c p 1 0 x
    let ox := fun k : ℕ ↦ VariationalAnalysis.tikhonovMin f (tikhSeq c p k)
    let fT := fun k : ℕ ↦ VariationalAnalysis.tikhonovFunc f (tikhSeq c p k)
    let aSeq : ℕ → ℝ := fun _ ↦ α / 4
    let bSeq : ℕ → ℝ := fun j ↦ (j : ℝ) ^ q
    let sSeq : ℕ → ℝ := fun j ↦ (c / (2 * α)) / (j : ℝ) ^ (p - q)
    let e := sec3E f α q c p x₀ x₁
    let β := max q (p - q)
    let a₁ : ℕ → ℝ := fun j ↦ max (-sec3Sigma bSeq aSeq α q c p 1 0 j) 0 * ‖x j‖ ^ 2
    let a₂ : ℕ → ℝ := fun j ↦ aSeq j * bSeq j * tikhSeq c p j * ‖ox j‖ ^ 2
    let diss : ℕ → ℝ := fun k ↦ sec3Xi bSeq 1 0 k * ‖u k‖ ^ 2 +
      sec3M aSeq bSeq 1 0 k * ((fT (k - 1) (x (k - 1))).toReal - (fT (k - 1) (ox (k - 1))).toReal) +
      sec3N aSeq bSeq α q c p sSeq k * ‖x (k - 1) - ox (k - 1)‖ ^ 2 +
      sec3Eta aSeq bSeq α q c p k * ‖x k - x (k - 1)‖ ^ 2
    ∃ K₀ : ℕ, 3 ≤ K₀ ∧ ∃ H_p C₁ C₂ c_nu C_sig c_m c_n c_eta c_xi : ℝ,
      0 < H_p ∧ 0 < C₁ ∧ 0 < C₂ ∧ 0 < c_nu ∧ 0 < C_sig ∧ 0 < c_m ∧ 0 < c_n ∧ 0 < c_eta ∧
      0 < c_xi ∧ H_p ^ (1 / β) < (K₀ : ℝ) ∧
      (∀ k ≥ K₀, 0 ≤ e k ∧ (k : ℝ) ^ (2 * q) ≤ sec3Mu bSeq 1 0 k ∧
        c_nu ≤ sec3Nu aSeq bSeq α q c p k ∧ 0 ≤ -sec3Sigma bSeq aSeq α q c p 1 0 k ∧
        -sec3Sigma bSeq aSeq α q c p 1 0 k ≤ C_sig * (k : ℝ) ^ (q - p) ∧
        c_m * (k : ℝ) ^ q ≤ sec3M aSeq bSeq 1 0 k ∧
        c_n * (k : ℝ) ^ (q - p) ≤ sec3N aSeq bSeq α q c p sSeq k ∧
        c_eta * (k : ℝ) ^ q ≤ sec3Eta aSeq bSeq α q c p k ∧
        c_xi * (k : ℝ) ^ (2 * q) ≤ sec3Xi bSeq 1 0 k ∧ (H_p / (k : ℝ) ^ β) * e k ≤ diss k) ∧
      (∀ k ≥ K₀ + 1, e (k + 1) - e k + diss k ≤ (a₁ k - a₁ (k - 1)) + (a₂ k - a₂ (k - 1)) +
        C₁ * (k : ℝ) ^ (2 * q - p - 1) + C₂ * (k : ℝ) ^ (max (p - q - 2) (q - 2))) := by
  intro x u ox fT aSeq bSeq sSeq e β a₁ a₂ diss
  set a : ℝ := α / 4; set s : ℝ := c / (2 * α)
  have ha_pos : 0 < a := by positivity
  have hs_pos : 0 < s := by positivity
  have hβ_pos : 0 < β := lt_max_of_lt_left hq0
  have hne : {z : H | IsMinOn f Set.univ z}.Nonempty := ⟨xStar, hxStar⟩
  have hmu := eventually_bounds_of_tendsto_div_rpow_pos zero_lt_two (tendsto_sec3Mu_unit_div q)
  have hnu_val : 0 < (α / 4) * (α - α / 4) := mul_pos ha_pos (by linarith only [hα])
  have hnu_ev : ∀ᶠ k : ℕ in atTop, (a * (α - a) / 2) ≤ sec3Nu aSeq bSeq α q c p k ∧
      sec3Nu aSeq bSeq α q c p k ≤ 2 * (a * (α - a)) := by
    dsimp only [a]; exact ((tendsto_sec3Nu_unit hq1 hp1 α c).eventually (Ioo_mem_nhds
      (by linarith only [hnu_val]) (by linarith only [hnu_val]))).mono fun _ h ↦ ⟨h.1.le, h.2.le⟩
  have hsig := eventually_bounds_of_tendsto_div_rpow_pos (mul_pos hc (by linarith : 0 < α - α / 4))
    (tendsto_neg_sec3Sigma_unit_div hq1 hp1 α c)
  have hm := eventually_bounds_of_tendsto_div_rpow_pos (mul_pos zero_lt_two ha_pos)
    (tendsto_sec3M_unit_div hq1 α)
  have hn_val : 0 < a * (c - s * α) := by
    rw [show c - s * α = c / 2 by dsimp only [s]; field_simp [hα.ne']; ring]; positivity
  have hn := eventually_bounds_of_tendsto_div_rpow_pos hn_val (tendsto_sec3N_unit_div hq1 hpq α c)
  have heta := eventually_bounds_of_tendsto_div_rpow_pos hα
    (tendsto_sec3Eta_unit_div hq0 hq1 hp1 α c)
  have hxi := eventually_bounds_of_tendsto_div_rpow_pos zero_lt_one (tendsto_sec3Xi_unit_div q)
  have ht := eventually_bounds_of_tendsto_div_rpow_pos (mul_pos hc (by linarith : 0 < p))
    (tendsto_sec3T_unit_div hq0 hp1 α c)
  have hab_pos : ∀ᶠ k : ℕ in atTop, 0 < a * ((k - 1 : ℕ) : ℝ) ^ q -
      alphaSeq α q k * a * (k : ℝ) ^ q :=
    (tendsto_ab_diff_unit hq1 α).eventually (lt_mem_nhds (mul_pos ha_pos hα))
  have hbq_ge : ∀ᶠ k : ℕ in atTop, a ≤ ((k - 1 : ℕ) : ℝ) ^ q :=
    (tendsto_atTop.mp ((tendsto_natCast_rpow_atTop hq0).comp (tendsto_sub_atTop_nat 1)) a).mono
      fun _ h ↦ h
  have hbsq := eventually_bounds_of_tendsto_div_rpow_pos (mul_pos hc (by linarith : 0 < p))
    (tendsto_b_sq_tikh_diff_div q p c)
  obtain ⟨C_S, hC_S_pos, hC_S⟩ := (sec3S_unit_isBigO hf hconv hlsc hne α hq1 hp1 hc).exists_pos
  set c_nu : ℝ := a * (α - a) / 2; set C_nu : ℝ := 2 * (a * (α - a))
  set C_sig : ℝ := 2 * (c * (α - a)); set c_m : ℝ := 2 * a / 2
  set c_n : ℝ := a * (c - s * α) / 2; set c_eta : ℝ := α / 2; set c_xi : ℝ := 1 / 2
  set C₁ : ℝ := 2 * (c * p) * ‖xStar‖ ^ 2 + 1; set C₂ : ℝ := C_S
  set H_p : ℝ := min (c_m / 2) (min (c_n / (2 * a ^ 2 + C_nu)) (min (c_eta / 4) (1 / 4)))
  have hC_sig : 0 < C_sig := mul_pos zero_lt_two (mul_pos hc (by dsimp only [a]; linarith))
  have hH_p : 0 < H_p := lt_min (by positivity)
    (lt_min (div_pos (by positivity) (by positivity)) (lt_min (by positivity) (by positivity)))
  obtain ⟨M_H, hM_H⟩ := exists_nat_gt (H_p ^ (1 / β))
  have hev := (eventually_ge_atTop (max 3 M_H)).and (hmu.and ((tendsto_sub_atTop_nat 1).eventually
    hmu |>.and (hnu_ev.and ((tendsto_sub_atTop_nat 1).eventually hnu_ev |>.and (hsig.and
    ((tendsto_sub_atTop_nat 1).eventually hsig |>.and (hm.and (hn.and (heta.and (hxi.and
    (ht.and (hab_pos.and (hbq_ge.and (hbsq.and hC_S.bound))))))))))))))
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp hev
  have hK₀_3 : 3 ≤ K₀ := (le_max_left 3 M_H).trans (hK₀ K₀ le_rfl).1
  have hK₀_H : H_p ^ (1 / β) < (K₀ : ℝ) := hM_H.trans_le
    (by exact_mod_cast (le_max_right 3 M_H).trans (hK₀ K₀ le_rfl).1)
  refine ⟨K₀, hK₀_3, H_p, C₁, C₂, c_nu, C_sig, c_m, c_n, c_eta, c_xi, hH_p, by positivity,
    hC_S_pos, by positivity, hC_sig, by positivity, by positivity, by positivity, by positivity,
    hK₀_H, fun k hk ↦ ?_, fun k hk ↦ ?_⟩
  · obtain ⟨hkM, hmu_k, hmu_1, hnu_k, hnu_1, hsig_k, _, hm_k, hn_k, heta_k, hxi_k, _, _, _, _, _⟩ :=
      hK₀ k hk
    have hmu1_le : sec3Mu bSeq 1 0 (k - 1) ≤ 2 * (k : ℝ) ^ (2 * q) := by
      rw [sec3Mu_def, stepSeq_one_zero, mul_one, show k - 1 - 1 = k - 2 by omega,
        rpow_sq (Nat.cast_nonneg _)]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _)
        (by exact_mod_cast Nat.sub_le k 2) (by positivity)) zero_le_two
    have hmu1_ge : ((k - 1 : ℕ) : ℝ) ^ (2 * q) ≤ sec3Mu bSeq 1 0 (k - 1) := by
      rw [sec3Mu_def, stepSeq_one_zero, mul_one, show k - 1 - 1 = k - 2 by omega,
        rpow_sq (Nat.cast_nonneg _)]
      have h1 := hmu_1.1; rw [sec3Mu_def, stepSeq_one_zero, mul_one,
        show k - 1 - 1 = k - 2 by omega, rpow_sq (Nat.cast_nonneg _)] at h1
      linarith only [h1]
    have hdiss := sec3E_diss_lower hf hconv hlsc hxStar hα hq0 hc x₀ x₁
      ((le_max_left 3 M_H).trans hkM) hH_p (by positivity) (by positivity) (by positivity)
      (by have h : H_p ≤ c_m / 2 := min_le_left _ _; linarith only [h])
      (by have h : H_p * (2 * a ^ 2 + C_nu) ≤ c_n := (le_div_iff₀
            (by positivity : 0 < 2 * a ^ 2 + C_nu)).mp ((min_le_right _ _).trans (min_le_left _ _))
          dsimp only [a] at h; linarith only [h])
      (by have h : H_p ≤ c_eta / 4 := (min_le_right _ _).trans ((min_le_right _ _).trans
            (min_le_left _ _)); linarith only [h])
      (by have h : H_p ≤ 1 / 4 := (min_le_right _ _).trans ((min_le_right _ _).trans
            (min_le_right _ _)); linarith only [h])
      ⟨hmu1_ge, hmu1_le⟩ ⟨(by positivity : (0 : ℝ) ≤ c_nu).trans hnu_1.1, hnu_1.2⟩
      hm_k.1 hn_k.1 heta_k.1
    exact ⟨hdiss.1, by linarith only [hmu_k.1], hnu_k.1,
      (mul_nonneg (div_nonneg (mul_nonneg hc.le (by linarith only [hα])) zero_le_two)
        (Real.rpow_nonneg (Nat.cast_nonneg k) _)).trans hsig_k.1,
      hsig_k.2, hm_k.1, hn_k.1, heta_k.1, hxi_k.1, hdiss.2⟩
  · have hk_ge : K₀ ≤ k := by omega
    obtain ⟨hkM, _, _, _, _, hsig_k, hsig_1, _, _, _, _, ht_k, hab_k, hbq_k, hbsq_k, hS_k⟩ :=
      hK₀ k hk_ge
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
    have hk1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hc_sig_half : 0 ≤ c * (α - α / 4) / 2 :=
      div_nonneg (mul_nonneg hc.le (by linarith only [hα])) zero_le_two
    have hsig_k_nn : 0 ≤ -sec3Sigma bSeq aSeq α q c p 1 0 k :=
      le_trans (mul_nonneg hc_sig_half (Real.rpow_nonneg hk_pos.le _)) hsig_k.1
    have hsig_1_nn : 0 ≤ -sec3Sigma bSeq aSeq α q c p 1 0 (k - 1) :=
      le_trans (mul_nonneg hc_sig_half (Real.rpow_nonneg hk1_pos.le _)) hsig_1.1
    have ht_nn : 0 ≤ sec3T aSeq bSeq α q c p 1 0 k :=
      le_trans (mul_nonneg (div_nonneg (mul_nonneg hc.le (by linarith only [hp1])) zero_le_two)
        (Real.rpow_nonneg hk_pos.le _)) ht_k.1
    have hmu_diff : 0 ≤ (2 * (bSeq (k - 1)) ^ 2 - 2 * aSeq (k - 1) * bSeq (k - 1)) *
        stepSeq 1 0 (k - 1) := by
      rw [stepSeq_one_zero, mul_one]; dsimp only [aSeq, bSeq]; dsimp only [a] at hbq_k; rw [sq]
      nlinarith only [Real.rpow_nonneg hk1_pos.le q, hbq_k]
    have hsdi_k := piatrSeq_eq_sdi f α q c p zero_lt_one 0 x₀ x₁ (k := k + 1) (by omega)
    rw [Nat.add_one_sub_one, show k + 1 - 2 = k - 1 by omega] at hsdi_k
    have hstep := sec3Energy_step_le hf hconv hlsc aSeq bSeq sSeq α q hc p zero_lt_one 0 x u
      ((le_max_left 3 M_H).trans hkM) (TauCeti.ne_top_of_mem_subdifferential (innerₗ H)
        (sdiSubgrad_mem_subdifferential hf hconv hlsc α q c p zero_lt_one 0 x₀ x₁ (k := k - 1)
          (by omega)))
      (sdiSubgrad_mem_subdifferential hf hconv hlsc α q c p zero_lt_one 0 x₀ x₁ (k := k)
        (by omega)) hsdi_k hmu_diff (by rw [stepSeq_one_zero, mul_one]; positivity)
      (div_pos hs_pos (Real.rpow_pos_of_pos hk1_pos _)) hab_k.le
    have he_diff : e (k + 1) - e k = (sec3Energy f aSeq bSeq α q c p 1 0 x u (k + 1) -
        sec3Energy f aSeq bSeq α q c p 1 0 x u k) + ((-sec3Sigma bSeq aSeq α q c p 1 0 k) *
          ‖x k‖ ^ 2 - (-sec3Sigma bSeq aSeq α q c p 1 0 (k - 1)) * ‖x (k - 1)‖ ^ 2) := by
      dsimp only [e, sec3E]; rw [Nat.add_one_sub_one]; ring
    have ha1_k : max (-sec3Sigma bSeq aSeq α q c p 1 0 k) 0 * ‖x k‖ ^ 2 =
        (-sec3Sigma bSeq aSeq α q c p 1 0 k) * ‖x k‖ ^ 2 := by rw [max_eq_left hsig_k_nn]
    have ha1_1 : max (-sec3Sigma bSeq aSeq α q c p 1 0 (k - 1)) 0 * ‖x (k - 1)‖ ^ 2 =
        (-sec3Sigma bSeq aSeq α q c p 1 0 (k - 1)) * ‖x (k - 1)‖ ^ 2 := by
      rw [max_eq_left hsig_1_nn]
    have ha2_eq : sec3A aSeq bSeq c p 1 0 k * ‖ox k‖ ^ 2 - aSeq (k - 1) * bSeq (k - 1) *
        stepSeq 1 0 (k - 1) * tikhSeq c p (k - 1) * ‖ox (k - 1)‖ ^ 2 =
        (aSeq k * bSeq k * tikhSeq c p k * ‖ox k‖ ^ 2 - aSeq (k - 1) * bSeq (k - 1) *
          tikhSeq c p (k - 1) * ‖ox (k - 1)‖ ^ 2) + (bSeq (k - 1)) ^ 2 *
          (tikhSeq c p (k - 1) - tikhSeq c p k) * ‖ox k‖ ^ 2 := by
      rw [sec3A_def, stepSeq_one_zero]; ring
    have hox_norm : ‖ox k‖ ^ 2 ≤ ‖xStar‖ ^ 2 := by
      have h1 := norm_tikhonovMin_tikhSeq_le_of_isMinOn hf hconv hlsc hc p (k := k) (by omega)
        hxStar
      nlinarith only [h1, norm_nonneg (ox k), norm_nonneg xStar]
    have hbsq_le : (bSeq (k - 1)) ^ 2 * (tikhSeq c p (k - 1) - tikhSeq c p k) * ‖ox k‖ ^ 2 ≤
        C₁ * (k : ℝ) ^ (2 * q - p - 1) := by
      have hprod := mul_le_mul hbsq_k.2 hox_norm (sq_nonneg _)
        (mul_nonneg (by positivity) (Real.rpow_nonneg hk_pos.le _))
      have hC1 : 2 * (c * p) * ‖xStar‖ ^ 2 * (k : ℝ) ^ (2 * q - p - 1) ≤
          C₁ * (k : ℝ) ^ (2 * q - p - 1) := by
        dsimp only [C₁]; linarith only [Real.rpow_nonneg hk_pos.le (2 * q - p - 1)]
      linarith only [hprod, hC1]
    have hS_le : sec3S f aSeq bSeq α q c p sSeq k ≤ C₂ * (k : ℝ) ^ (max (p - q - 2) (q - 2)) := by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hk_pos.le _)] at hS_k
      exact (le_abs_self _).trans hS_k
    have hT_nn : 0 ≤ sec3T aSeq bSeq α q c p 1 0 k * ‖x (k - 1)‖ ^ 2 :=
      mul_nonneg ht_nn (sq_nonneg _)
    dsimp only [diss, fT, ox, a₁, a₂] at ha2_eq hox_norm hbsq_le ⊢
    linarith only [hstep, he_diff, ha1_k, ha1_1, ha2_eq, hbsq_le, hS_le, hT_nn]

private lemma sec3E_rhs_bounds {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {f : H → EReal} (hf : VariationalAnalysis.IsProperPotential f)
    (hconv : Convex ℝ {p : H × ℝ | f p.1 ≤ p.2}) (hlsc : LowerSemicontinuous f)
    {xStar : H} (hxStar : IsMinOn f Set.univ xStar) {α q c p C_sig M_x : ℝ} (hc : 0 < c)
    (hCsig : 0 ≤ C_sig) (x₀ x₁ : H) {n : ℕ} (hn : 1 ≤ n)
    (hx_bd : ‖piatrSeq f α q c p 1 0 x₀ x₁ n‖ ≤ M_x)
    (hsig_nn : 0 ≤ -sec3Sigma (fun j ↦ (j : ℝ) ^ q) (fun _ ↦ α / 4) α q c p 1 0 n)
    (hsig_le : -sec3Sigma (fun j ↦ (j : ℝ) ^ q) (fun _ ↦ α / 4) α q c p 1 0 n ≤
      C_sig * (n : ℝ) ^ (q - p)) (hα : 0 ≤ α) :
    max (-sec3Sigma (fun j ↦ (j : ℝ) ^ q) (fun _ ↦ α / 4) α q c p 1 0 n) 0 *
        ‖piatrSeq f α q c p 1 0 x₀ x₁ n‖ ^ 2 ≤ C_sig * M_x ^ 2 * (n : ℝ) ^ (q - p) ∧
      (α / 4) * (n : ℝ) ^ q * tikhSeq c p n *
        ‖VariationalAnalysis.tikhonovMin f (tikhSeq c p n)‖ ^ 2 ≤
          (α / 4) * c * ‖xStar‖ ^ 2 * (n : ℝ) ^ (q - p) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hnx : ‖piatrSeq f α q c p 1 0 x₀ x₁ n‖ ^ 2 ≤ M_x ^ 2 := by
    nlinarith only [hx_bd, norm_nonneg (piatrSeq f α q c p 1 0 x₀ x₁ n)]
  have ha1 : max (-sec3Sigma (fun j ↦ (j : ℝ) ^ q) (fun _ ↦ α / 4) α q c p 1 0 n) 0 *
      ‖piatrSeq f α q c p 1 0 x₀ x₁ n‖ ^ 2 ≤ C_sig * M_x ^ 2 * (n : ℝ) ^ (q - p) := by
    rw [max_eq_left hsig_nn]
    exact (mul_le_mul hsig_le hnx (sq_nonneg _)
      (mul_nonneg hCsig (Real.rpow_nonneg hn_pos.le _))).trans_eq (by ring)
  have hox := norm_tikhonovMin_tikhSeq_le_of_isMinOn hf hconv hlsc hc p (k := n) hn hxStar
  have hox_le : ‖VariationalAnalysis.tikhonovMin f (tikhSeq c p n)‖ ^ 2 ≤ ‖xStar‖ ^ 2 := by
    nlinarith only [hox, norm_nonneg (VariationalAnalysis.tikhonovMin f (tikhSeq c p n)),
      norm_nonneg xStar]
  have hcoef : (α / 4) * (n : ℝ) ^ q * tikhSeq c p n = (α / 4) * c * (n : ℝ) ^ (q - p) := by
    rw [tikhSeq_def, Real.rpow_sub hn_pos]; ring
  refine ⟨ha1, ?_⟩; calc _ = ((α / 4) * c * (n : ℝ) ^ (q - p)) *
      ‖VariationalAnalysis.tikhonovMin f (tikhSeq c p n)‖ ^ 2 := by rw [hcoef]
    _ ≤ ((α / 4) * c * (n : ℝ) ^ (q - p)) * ‖xStar‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hox_le (by positivity)
    _ = _ := by ring

private lemma summable_rpow_shift_sub_one {q : ℝ} {g : ℕ → ℝ} (hg_nn : ∀ᶠ k : ℕ in atTop, 0 ≤ g k)
    (hsum : Summable (fun k : ℕ ↦ (k : ℝ) ^ q * g (k - 1))) :
    Summable (fun k : ℕ ↦ (k : ℝ) ^ q * g k) := by
  have hsh := (summable_nat_add_iff 1).mpr hsum; simp only [Nat.add_sub_cancel] at hsh
  obtain ⟨C_sh, _, hC_sh⟩ := (isBigO_natCast_rpow_add 1 q).exists_pos
  refine Summable.of_norm_bounded_eventually_nat (hsh.mul_left C_sh) ?_
  filter_upwards [hg_nn, hC_sh.bound] with k hnn hbd
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg k) _), Real.norm_of_nonneg
    (Real.rpow_nonneg (Nat.cast_nonneg _) _)] at hbd
  rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg k) _) hnn), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hbd hnn

private lemma sec3E_unit_decay {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {f : H → EReal} (hf : VariationalAnalysis.IsProperPotential f)
    (hconv : Convex ℝ {p : H × ℝ | f p.1 ≤ p.2}) (hlsc : LowerSemicontinuous f)
    {xStar : H} (hxStar : IsMinOn f Set.univ xStar) {α q c p : ℝ} (hα : 0 < α)
    (hq0 : 0 < q) (hq1 : q < 1) (hc : 0 < c) (hp1 : 1 < p) (hpq : p < q + 1) (x₀ x₁ : H) :
    ∃ K₀ : ℕ, 3 ≤ K₀ ∧ ∃ c_nu : ℝ, 0 < c_nu ∧
      (∀ k ≥ K₀, (k : ℝ) ^ (2 * q) ≤ sec3Mu (fun j ↦ (j : ℝ) ^ q) 1 0 k ∧
        c_nu ≤ sec3Nu (fun _ : ℕ ↦ α / 4) (fun j ↦ (j : ℝ) ^ q) α q c p k) ∧
      ∃ C_e > 0, ∀ᶠ n : ℕ in atTop, sec3E f α q c p x₀ x₁ (n + 1) ≤
        C_e * ((n : ℝ) ^ (q - p) + (n : ℝ) ^ (2 * q - p - 1 + max q (p - q)) +
          (n : ℝ) ^ max (p - q - 2 + max q (p - q)) (q - 2 + max q (p - q))) := by
  set x := piatrSeq f α q c p 1 0 x₀ x₁
  set ox := fun k : ℕ ↦ VariationalAnalysis.tikhonovMin f (tikhSeq c p k)
  set aSeq : ℕ → ℝ := fun _ ↦ α / 4; set bSeq : ℕ → ℝ := fun j ↦ (j : ℝ) ^ q
  set e := sec3E f α q c p x₀ x₁; set β := max q (p - q)
  set a₁ : ℕ → ℝ := fun j ↦ max (-sec3Sigma bSeq aSeq α q c p 1 0 j) 0 * ‖x j‖ ^ 2
  set a₂ : ℕ → ℝ := fun j ↦ aSeq j * bSeq j * tikhSeq c p j * ‖ox j‖ ^ 2
  obtain ⟨K₀, hK₀_3, H_p, C₁, C₂, c_nu, C_sig, _, _, _, _, hH_p, hC₁, hC₂, hc_nu, hC_sig,
      _, _, _, _, hK₀_H, hge, hstep⟩ :=
    sec3E_unit_master hf hconv hlsc hxStar hα hq0 hq1 hc hp1 hpq x₀ x₁
  have hβ0 : 0 < β := lt_max_of_lt_left hq0; have hβ1 : β < 1 := max_lt hq1 (by linarith)
  have hne : {z : H | IsMinOn f Set.univ z}.Nonempty := ⟨xStar, hxStar⟩
  obtain ⟨M_x, hM_x⟩ := isBounded_iff_forall_norm_le.mp (boundedness_piatrSeq hf hconv hlsc hne hc
    zero_lt_one hα hq0 hq1 le_rfl hp1 hpq x₀ x₁)
  set π : ℕ → ℝ := piSeq H_p β K₀
  have hpi_step : ∀ n ≥ K₀ + 1, π n * e (n + 1) - π K₀ * e (K₀ + 1) ≤
      a₁ n * π n + a₂ n * π n + C₁ * ∑ k ∈ Finset.Icc K₀ n, (k : ℝ) ^ (2 * q - p - 1) * π k +
      C₂ * ∑ k ∈ Finset.Icc K₀ n, (k : ℝ) ^ max (p - q - 2) (q - 2) * π k := fun n hn ↦ by
    have hmul_le : ∀ k ∈ Finset.Icc (K₀ + 1) n, π k * e (k + 1) - π (k - 1) * e k ≤
        π k * (a₁ k - a₁ (k - 1)) + π k * (a₂ k - a₂ (k - 1)) +
          C₁ * ((k : ℝ) ^ (2 * q - p - 1) * π k) +
          C₂ * ((k : ℝ) ^ max (p - q - 2) (q - 2) * π k) := fun k hk ↦ by
      have hk_ge : K₀ + 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hfac := one_sub_div_rpow_pos_and_lt_one hH_p hβ0 hK₀_H (by omega : K₀ ≤ k)
      have hpi_rel : π k * (1 - H_p / (k : ℝ) ^ β) = π (k - 1) := by
        dsimp only [π]; rw [piSeq_eq_mul_piSeq_pred H_p β hk_ge, mul_assoc,
          inv_mul_cancel₀ hfac.1.ne', mul_one]
      have he_rel : e (k + 1) - (1 - H_p / (k : ℝ) ^ β) * e k ≤ (a₁ k - a₁ (k - 1)) +
          (a₂ k - a₂ (k - 1)) + C₁ * (k : ℝ) ^ (2 * q - p - 1) +
          C₂ * (k : ℝ) ^ max (p - q - 2) (q - 2) := by
        have hid : e (k + 1) - (1 - H_p / (k : ℝ) ^ β) * e k =
            e (k + 1) - e k + (H_p / (k : ℝ) ^ β) * e k := by ring
        dsimp only [e, β, a₁, a₂, aSeq, bSeq, ox] at hid ⊢
        linarith only [hid, (hge k (by omega)).2.2.2.2.2.2.2.2.2, hstep k hk_ge]
      have hmul := mul_le_mul_of_nonneg_left he_rel (piSeq_pos hH_p hβ0 hK₀_H k).le
      rw [mul_sub, ← mul_assoc, hpi_rel] at hmul; linarith only [hmul]
    have hsum_le := Finset.sum_le_sum hmul_le
    have htel : ∑ k ∈ Finset.Icc (K₀ + 1) n, (π k * e (k + 1) - π (k - 1) * e k) =
        π n * e (n + 1) - π K₀ * e (K₀ + 1) := by
      simpa only [Nat.add_sub_cancel, Nat.add_one_sub_one] using
        sum_Icc_sub_eq (fun k ↦ π (k - 1) * e k) hn
    have hsub : ∀ γ : ℝ, ∑ k ∈ Finset.Icc (K₀ + 1) n, (k : ℝ) ^ γ * π k ≤
        ∑ k ∈ Finset.Icc K₀ n, (k : ℝ) ^ γ * π k := fun γ ↦
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc (Nat.le_succ K₀) le_rfl)
        fun k _ _ ↦ mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg k) _)
          (piSeq_pos hH_p hβ0 hK₀_H k).le
    have ha1_sum := sum_Icc_piSeq_mul_sub_le (a := a₁) hH_p hβ0 hK₀_H
      (fun j ↦ mul_nonneg (le_max_right _ _) (sq_nonneg _)) n
    have ha2_sum := sum_Icc_piSeq_mul_sub_le (a := a₂) hH_p hβ0 hK₀_H (fun j ↦ by
      dsimp only [a₂, aSeq, bSeq]; rw [tikhSeq_def]
      exact mul_nonneg (mul_nonneg (mul_nonneg (by linarith only [hα.le] : 0 ≤ α / 4)
        (Real.rpow_nonneg (Nat.cast_nonneg _) _))
        (div_nonneg hc.le (Real.rpow_nonneg (Nat.cast_nonneg _) _))) (sq_nonneg _)) n
    rw [htel] at hsum_le; simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_le
    dsimp only [π] at hsum_le ⊢
    linarith only [hsum_le, ha1_sum, ha2_sum,
      mul_le_mul_of_nonneg_left (hsub (2 * q - p - 1)) hC₁.le,
      mul_le_mul_of_nonneg_left (hsub (max (p - q - 2) (q - 2))) hC₂.le]
  obtain ⟨_, S₁, _, _, hS₁_bd⟩ := sum_Icc_rpow_mul_piSeq_bounds hH_p hβ0 hβ1 hK₀_H (2 * q - p - 1)
  obtain ⟨_, S₂, _, _, hS₂_bd⟩ := sum_Icc_rpow_mul_piSeq_bounds hH_p hβ0 hβ1 hK₀_H
    (max (p - q - 2) (q - 2))
  obtain ⟨c_pi, _, hc_pi, _, hpi_exp⟩ := piSeq_rpow_bounds hH_p hβ0 hβ1 hK₀_H
  have h1β : 0 < 1 - β := sub_pos.mpr hβ1
  have hpi_inv : ∀ᶠ n : ℕ in atTop, (π n)⁻¹ ≤ (n : ℝ) ^ (q - p) := by
    have hexp_lim := (_root_.tendsto_exp_mul_div_rpow_atTop ((p - q) / (1 - β)) c_pi hc_pi).comp
      (tendsto_natCast_rpow_atTop h1β)
    filter_upwards [eventually_ge_atTop 1, hpi_exp, tendsto_atTop.mp hexp_lim 1] with
      n hn hexp hge1
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hrpow_eq : ((n : ℝ) ^ (1 - β)) ^ ((p - q) / (1 - β)) = (n : ℝ) ^ (p - q) := by
      rw [← Real.rpow_mul hn_pos.le, mul_div_cancel₀ _ h1β.ne']
    rw [Function.comp_apply, hrpow_eq] at hge1
    rw [show q - p = -(p - q) by ring, Real.rpow_neg hn_pos.le]
    exact (inv_le_inv₀ (piSeq_pos hH_p hβ0 hK₀_H n) (Real.rpow_pos_of_pos hn_pos (p - q))).mpr
      (((one_le_div (Real.rpow_pos_of_pos hn_pos (p - q))).mp hge1).trans hexp.1)
  set C0 : ℝ := C_sig * M_x ^ 2 + (α / 4) * c * ‖xStar‖ ^ 2 +
    piSeq H_p β K₀ K₀ * max (e (K₀ + 1)) 0
  set C_e : ℝ := max C0 (max (C₁ * S₁) (C₂ * S₂)) + 1
  refine ⟨K₀, hK₀_3, c_nu, hc_nu, fun k hk ↦ ⟨(hge k hk).2.1, (hge k hk).2.2.1⟩, C_e,
    by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (K₀ + 1), hS₁_bd, hS₂_bd, hpi_inv]
    with n hn hS1 hS2 hinv_n
  have hk_p := hge n (by omega); have hpi_n := piSeq_pos hH_p hβ0 hK₀_H n
  have hπK₀_nn : 0 ≤ π K₀ := (piSeq_pos hH_p hβ0 hK₀_H K₀).le
  have hrhs := sec3E_rhs_bounds hf hconv hlsc hxStar hc hC_sig.le x₀ x₁ (by omega : 1 ≤ n)
    (hM_x (x n) ⟨n, rfl⟩) hk_p.2.2.2.1 hk_p.2.2.2.2.1 hα.le
  have ha1' := mul_le_mul_of_nonneg_right hrhs.1 hpi_n.le
  have ha2' := mul_le_mul_of_nonneg_right hrhs.2 hpi_n.le
  have hinit_le : π K₀ * e (K₀ + 1) ≤ (π K₀ * max (e (K₀ + 1)) 0 * (n : ℝ) ^ (q - p)) * π n := by
    calc π K₀ * e (K₀ + 1) ≤ (π K₀ * max (e (K₀ + 1)) 0) * 1 := by
          rw [mul_one]; exact mul_le_mul_of_nonneg_left (le_max_left _ _) hπK₀_nn
      _ ≤ (π K₀ * max (e (K₀ + 1)) 0) * ((n : ℝ) ^ (q - p) * π n) :=
          mul_le_mul_of_nonneg_left ((inv_le_iff_one_le_mul₀ hpi_n).mp hinv_n)
            (mul_nonneg hπK₀_nn (le_max_right _ _))
      _ = _ := by ring
  have hS1' : C₁ * ∑ k ∈ Finset.Icc K₀ n, (k : ℝ) ^ (2 * q - p - 1) * π k ≤
      (C₁ * S₁ * (n : ℝ) ^ (2 * q - p - 1 + β)) * π n :=
    (mul_le_mul_of_nonneg_left hS1.2 hC₁.le).trans_eq (by ring)
  have hS2' : C₂ * ∑ k ∈ Finset.Icc K₀ n, (k : ℝ) ^ (max (p - q - 2) (q - 2)) * π k ≤
      (C₂ * S₂ * (n : ℝ) ^ max (p - q - 2 + β) (q - 2 + β)) * π n :=
    (mul_le_mul_of_nonneg_left hS2.2 hC₂.le).trans_eq (by rw [← max_add_add_right]; ring)
  have he_bd : e (n + 1) ≤ C0 * (n : ℝ) ^ (q - p) + C₁ * S₁ * (n : ℝ) ^ (2 * q - p - 1 + β) +
      C₂ * S₂ * (n : ℝ) ^ max (p - q - 2 + β) (q - 2 + β) := by
    refine le_of_mul_le_mul_right ?_ hpi_n
    have hπe := hpi_step n hn
    dsimp only [C0, π, e, β, a₁, a₂, aSeq, bSeq, ox, x] at hπe ha1' ha2' hinit_le hS1' hS2' ⊢
    rw [mul_comm (sec3E f α q c p x₀ x₁ (n + 1)) (piSeq H_p (max q (p - q)) K₀ n),
      add_mul, add_mul, add_mul, add_mul]
    rw [mul_comm (piSeq H_p (max q (p - q)) K₀ K₀) (sec3E f α q c p x₀ x₁ (K₀ + 1))] at *
    linarith only [hπe, ha1', ha2', hinit_le, hS1', hS2']
  have hC0_le : C0 ≤ C_e := (le_max_left _ _).trans (by linarith only)
  have hCS1_le : C₁ * S₁ ≤ C_e :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans (by linarith only)
  have hCS2_le : C₂ * S₂ ≤ C_e :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans (by linarith only)
  refine he_bd.trans ?_; rw [mul_add, mul_add]
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_right hC0_le (Real.rpow_nonneg
    (Nat.cast_nonneg n) _)) (mul_le_mul_of_nonneg_right hCS1_le (Real.rpow_nonneg
    (Nat.cast_nonneg n) _))) (mul_le_mul_of_nonneg_right hCS2_le (Real.rpow_nonneg
    (Nat.cast_nonneg n) _))

private lemma sec3E_unit_summable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {f : H → EReal} (hf : VariationalAnalysis.IsProperPotential f)
    (hconv : Convex ℝ {p : H × ℝ | f p.1 ≤ p.2}) (hlsc : LowerSemicontinuous f)
    {xStar : H} (hxStar : IsMinOn f Set.univ xStar) {α q c p : ℝ} (hα : 0 < α)
    (hq0 : 0 < q) (hq1 : q < 1) (hc : 0 < c) (hp1 : 1 < p) (hpq : p < q + 1)
    (h2qp : 2 * q < p) (x₀ x₁ : H) :
    let x := piatrSeq f α q c p 1 0 x₀ x₁
    let u := sdiSubgrad f α q c p 1 0 x
    let ox := fun k : ℕ ↦ VariationalAnalysis.tikhonovMin f (tikhSeq c p k)
    let fT := fun k : ℕ ↦ VariationalAnalysis.tikhonovFunc f (tikhSeq c p k)
    Summable (fun k : ℕ ↦ (k : ℝ) ^ q * ((fT k (x k)).toReal - (fT k (ox k)).toReal)) ∧
      Summable (fun k : ℕ ↦ (k : ℝ) ^ (2 * q) * ‖u k‖ ^ 2) ∧
      Summable (fun k : ℕ ↦ (k : ℝ) ^ q * ‖x (k + 1) - x k‖ ^ 2) := by
  intro x u ox fT
  set aSeq : ℕ → ℝ := fun _ ↦ α / 4; set bSeq : ℕ → ℝ := fun j ↦ (j : ℝ) ^ q
  set sSeq : ℕ → ℝ := fun j ↦ (c / (2 * α)) / (j : ℝ) ^ (p - q)
  set e := sec3E f α q c p x₀ x₁
  set a₁ : ℕ → ℝ := fun j ↦ max (-sec3Sigma bSeq aSeq α q c p 1 0 j) 0 * ‖x j‖ ^ 2
  set a₂ : ℕ → ℝ := fun j ↦ aSeq j * bSeq j * tikhSeq c p j * ‖ox j‖ ^ 2
  set diss : ℕ → ℝ := fun k ↦ sec3Xi bSeq 1 0 k * ‖u k‖ ^ 2 +
    sec3M aSeq bSeq 1 0 k * ((fT (k - 1) (x (k - 1))).toReal - (fT (k - 1) (ox (k - 1))).toReal) +
    sec3N aSeq bSeq α q c p sSeq k * ‖x (k - 1) - ox (k - 1)‖ ^ 2 +
    sec3Eta aSeq bSeq α q c p k * ‖x k - x (k - 1)‖ ^ 2
  obtain ⟨K₀, _, _, C₁, C₂, _, C_sig, c_m, c_n, c_eta, c_xi, _, hC₁, hC₂, _, hC_sig, hc_m, hc_n,
      hc_eta, hc_xi, _, hge, hstep⟩ :=
    sec3E_unit_master hf hconv hlsc hxStar hα hq0 hq1 hc hp1 hpq x₀ x₁
  have hne : {z : H | IsMinOn f Set.univ z}.Nonempty := ⟨xStar, hxStar⟩
  obtain ⟨M_x, hM_x⟩ := isBounded_iff_forall_norm_le.mp (boundedness_piatrSeq hf hconv hlsc hne hc
    zero_lt_one hα hq0 hq1 le_rfl hp1 hpq x₀ x₁)
  have hsum1 : Summable (fun k : ℕ ↦ (k : ℝ) ^ (2 * q - p - 1)) :=
    Real.summable_nat_rpow.mpr (by linarith)
  have hsum2 : Summable (fun k : ℕ ↦ (k : ℝ) ^ (max (p - q - 2) (q - 2))) :=
    Real.summable_nat_rpow.mpr (max_lt (by linarith) (by linarith))
  set K₁ : ℕ := K₀ + 1
  set B_rhs : ℝ := e K₁ + C_sig * M_x ^ 2 + (α / 4) * c * ‖xStar‖ ^ 2 +
    C₁ * ∑' k : ℕ, (k : ℝ) ^ (2 * q - p - 1) + C₂ * ∑' k : ℕ, (k : ℝ) ^ (max (p - q - 2) (q - 2))
  have hB_nn : 0 ≤ B_rhs := add_nonneg (add_nonneg (add_nonneg (add_nonneg (hge K₁ (by omega)).1
    (mul_nonneg hC_sig.le (sq_nonneg M_x))) (by positivity)) (mul_nonneg hC₁.le (tsum_nonneg fun k ↦
    Real.rpow_nonneg (Nat.cast_nonneg k) _))) (mul_nonneg hC₂.le (tsum_nonneg fun k ↦
    Real.rpow_nonneg (Nat.cast_nonneg k) _))
  have hdiss_sum_le : ∀ n : ℕ, ∑ k ∈ Finset.Icc K₁ n, diss k ≤ B_rhs := fun n ↦ by
    by_cases hn : n < K₁
    · rw [Finset.Icc_eq_empty_of_lt hn, Finset.sum_empty]; exact hB_nn
    · have hn_ge : K₁ ≤ n := Nat.le_of_not_lt hn
      have hsum := Finset.sum_le_sum fun k (hk : k ∈ Finset.Icc K₁ n) ↦
        hstep k (Finset.mem_Icc.mp hk).1
      rw [Finset.sum_add_distrib, sum_Icc_sub_eq e hn_ge] at hsum
      have htel : ∀ g : ℕ → ℝ, ∑ k ∈ Finset.Icc K₁ n, (g k - g (k - 1)) = g n - g K₀ := fun g ↦ by
        simpa only [Nat.add_sub_cancel, show K₁ - 1 = K₀ by omega] using
          sum_Icc_sub_eq (fun k ↦ g (k - 1)) hn_ge
      have hgn := hge n (by omega)
      have hrhs := sec3E_rhs_bounds hf hconv hlsc hxStar hc hC_sig.le x₀ x₁ (by omega : 1 ≤ n)
        (hM_x (x n) ⟨n, rfl⟩) hgn.2.2.2.1 hgn.2.2.2.2.1 hα.le
      have hnpow : (n : ℝ) ^ (q - p) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos
        (Nat.one_le_cast.mpr (by omega)) (by linarith)
      have ha1_n := hrhs.1.trans (mul_le_of_le_one_right (mul_nonneg hC_sig.le (sq_nonneg M_x))
        hnpow)
      have ha2_n : a₂ n ≤ (α / 4) * c * ‖xStar‖ ^ 2 := by
        dsimp only [a₂, aSeq, bSeq]
        exact hrhs.2.trans (mul_le_of_le_one_right (by positivity) hnpow)
      have ha1_0 : 0 ≤ a₁ K₀ := mul_nonneg (le_max_right _ _) (sq_nonneg _)
      have ha2_0 : 0 ≤ a₂ K₀ := by
        dsimp only [a₂, aSeq, bSeq]
        exact mul_nonneg (mul_nonneg (mul_nonneg (by linarith only [hα.le] : 0 ≤ α / 4)
          (Real.rpow_nonneg (Nat.cast_nonneg _) _))
          (tikhSeq_pos hc p (by omega : 1 ≤ K₀)).le) (sq_nonneg _)
      have hs1 : ∑ k ∈ Finset.Icc K₁ n, C₁ * (k : ℝ) ^ (2 * q - p - 1) ≤
          C₁ * ∑' k : ℕ, (k : ℝ) ^ (2 * q - p - 1) := by
        rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left
          (hsum1.sum_le_tsum _ fun k _ ↦ Real.rpow_nonneg (Nat.cast_nonneg k) _) hC₁.le
      have hs2 : ∑ k ∈ Finset.Icc K₁ n, C₂ * (k : ℝ) ^ (max (p - q - 2) (q - 2)) ≤
          C₂ * ∑' k : ℕ, (k : ℝ) ^ (max (p - q - 2) (q - 2)) := by
        rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left
          (hsum2.sum_le_tsum _ fun k _ ↦ Real.rpow_nonneg (Nat.cast_nonneg k) _) hC₂.le
      have he_n : 0 ≤ e (n + 1) := (hge (n + 1) (by omega)).1
      have htel_a1 := htel a₁; have htel_a2 := htel a₂
      dsimp only [B_rhs]
      dsimp only [e, x, u, fT, ox, diss, a₁, a₂, aSeq, bSeq, sSeq] at hsum htel_a1 htel_a2 ⊢
      dsimp only [e, x, u, fT, ox, diss, a₁, a₂, aSeq, bSeq, sSeq] at ha1_0 ha2_0 ha2_n he_n
      simp only [Finset.sum_add_distrib] at hsum ⊢
      rw [htel_a1, htel_a2] at hsum
      linarith only [hsum, ha1_n, ha2_n, ha1_0, ha2_0, hs1, hs2, he_n]
  have hterm_le : ∀ k ≥ K₁, c_xi * ((k : ℝ) ^ (2 * q) * ‖u k‖ ^ 2) ≤ diss k ∧
      c_m * ((k : ℝ) ^ q * ((fT (k - 1) (x (k - 1))).toReal - (fT (k - 1) (ox (k - 1))).toReal)) ≤
        diss k ∧
      c_eta * ((k : ℝ) ^ q * ‖x k - x (k - 1)‖ ^ 2) ≤ diss k := fun k hk ↦ by
    have hgk := hge k (by omega)
    have hgap := tikhonovFunc_gap_nonneg hf hconv hlsc hxStar α q hc p zero_lt_one 0 x₀ x₁
      (by omega : 2 ≤ k - 1)
    have ht1 : 0 ≤ sec3Xi bSeq 1 0 k * ‖u k‖ ^ 2 := mul_nonneg ((mul_nonneg hc_xi.le
      (Real.rpow_nonneg (Nat.cast_nonneg k) _)).trans hgk.2.2.2.2.2.2.2.2.1) (sq_nonneg _)
    have ht2 : 0 ≤ sec3M aSeq bSeq 1 0 k * ((fT (k - 1) (x (k - 1))).toReal -
        (fT (k - 1) (ox (k - 1))).toReal) := mul_nonneg ((mul_nonneg hc_m.le
      (Real.rpow_nonneg (Nat.cast_nonneg k) _)).trans hgk.2.2.2.2.2.1) hgap
    have ht3 : 0 ≤ sec3N aSeq bSeq α q c p sSeq k * ‖x (k - 1) - ox (k - 1)‖ ^ 2 := mul_nonneg
      ((mul_nonneg hc_n.le (Real.rpow_nonneg (Nat.cast_nonneg k) _)).trans hgk.2.2.2.2.2.2.1)
      (sq_nonneg _)
    have ht4 : 0 ≤ sec3Eta aSeq bSeq α q c p k * ‖x k - x (k - 1)‖ ^ 2 := mul_nonneg
      ((mul_nonneg hc_eta.le (Real.rpow_nonneg (Nat.cast_nonneg k) _)).trans hgk.2.2.2.2.2.2.2.1)
      (sq_nonneg _)
    have hb1 := mul_le_mul_of_nonneg_right hgk.2.2.2.2.2.2.2.2.1 (sq_nonneg ‖u k‖)
    have hb2 := mul_le_mul_of_nonneg_right hgk.2.2.2.2.2.1 hgap
    have hb3 := mul_le_mul_of_nonneg_right hgk.2.2.2.2.2.2.2.1 (sq_nonneg ‖x k - x (k - 1)‖)
    dsimp only [diss]; exact ⟨by linarith only [hb1, ht2, ht3, ht4],
      by linarith only [hb2, ht1, ht3, ht4], by linarith only [hb3, ht1, ht2, ht3]⟩
  have hsum_u := summable_of_eventually_nonneg_of_sum_Icc_le
    (a := fun k : ℕ ↦ (k : ℝ) ^ (2 * q) * ‖u k‖ ^ 2) (K := K₁) (C := B_rhs / c_xi)
    (fun _ _ ↦ by positivity) fun n ↦ (le_div_iff₀' hc_xi).mpr (by
      rw [Finset.mul_sum]
      exact (Finset.sum_le_sum fun k hk ↦ (hterm_le k (Finset.mem_Icc.mp hk).1).1).trans
        (hdiss_sum_le n))
  have hsum_fT_pred := summable_of_eventually_nonneg_of_sum_Icc_le
    (a := fun k : ℕ ↦ (k : ℝ) ^ q *
      ((fT (k - 1) (x (k - 1))).toReal - (fT (k - 1) (ox (k - 1))).toReal))
    (K := K₁) (C := B_rhs / c_m)
    (fun k hk ↦ mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg k) _) (tikhonovFunc_gap_nonneg hf
      hconv hlsc hxStar α q hc p zero_lt_one 0 x₀ x₁ (by omega : 2 ≤ k - 1)))
    fun n ↦ (le_div_iff₀' hc_m).mpr (by
      rw [Finset.mul_sum]
      exact (Finset.sum_le_sum fun k hk ↦ (hterm_le k (Finset.mem_Icc.mp hk).1).2.1).trans
        (hdiss_sum_le n))
  have hsum_fT := summable_rpow_shift_sub_one (eventually_ge_atTop 2 |>.mono fun _ hk ↦
    tikhonovFunc_gap_nonneg hf hconv hlsc hxStar α q hc p zero_lt_one 0 x₀ x₁ hk) hsum_fT_pred
  have hsum_v_pred := summable_of_eventually_nonneg_of_sum_Icc_le
    (a := fun k : ℕ ↦ (k : ℝ) ^ q * ‖x k - x (k - 1)‖ ^ 2) (K := K₁) (C := B_rhs / c_eta)
    (fun _ _ ↦ by positivity) fun n ↦ (le_div_iff₀' hc_eta).mpr (by
      rw [Finset.mul_sum]
      exact (Finset.sum_le_sum fun k hk ↦ (hterm_le k (Finset.mem_Icc.mp hk).1).2.2).trans
        (hdiss_sum_le n))
  have hsum_v := summable_rpow_shift_sub_one (q := q) (g := fun k ↦ ‖x (k + 1) - x k‖ ^ 2)
    (Eventually.of_forall fun _ ↦ sq_nonneg _) (hsum_v_pred.congr fun k ↦ by
      by_cases hk : 1 ≤ k
      · rw [show k - 1 + 1 = k by omega]
      · simp only [Nat.not_le, Nat.lt_one_iff] at hk; subst hk
        simp only [Nat.zero_sub, Nat.zero_add, CharP.cast_eq_zero, Real.zero_rpow hq0.ne',
          zero_mul])
  exact ⟨hsum_fT, hsum_u, hsum_v⟩

private lemma vel_sq_and_subgrad_sq_isBigO {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {f : H → EReal}
    (hf : VariationalAnalysis.IsProperPotential f)
    (hconv : Convex ℝ {p : H × ℝ | f p.1 ≤ p.2}) (hlsc : LowerSemicontinuous f)
    (hne : {x : H | IsMinOn f Set.univ x}.Nonempty) {α q c p : ℝ} (hα : 0 < α)
    (hq0 : 0 < q) (hq1 : q < 1) (hc : 0 < c) (hp1 : 1 < p) (hpq : p < q + 1) (x₀ x₁ : H)
    {E F : ℝ} (hF : F ≤ E / 2) (hpE : -p ≤ E / 2 - q)
    (hV_bd : ∀ᶠ n : ℕ in atTop, sec3V f (fun _ ↦ α / 4) (fun j ↦ (j : ℝ) ^ q) c p 1 0
        (piatrSeq f α q c p 1 0 x₀ x₁) (sdiSubgrad f α q c p 1 0 (piatrSeq f α q c p 1 0 x₀ x₁))
        (n + 1) ≤ sec3E f α q c p x₀ x₁ (n + 1))
    (hxox : (fun n : ℕ ↦ piatrSeq f α q c p 1 0 x₀ x₁ n -
      VariationalAnalysis.tikhonovMin f (tikhSeq c p n)) =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ F)
    (hE_bd : (fun n : ℕ ↦ sec3E f α q c p x₀ x₁ (n + 1)) =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ E) :
    (fun n : ℕ ↦ ‖piatrSeq f α q c p 1 0 x₀ x₁ n - piatrSeq f α q c p 1 0 x₀ x₁ (n - 1)‖ ^ 2)
        =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (E - 2 * q)) ∧
      (fun n : ℕ ↦ ‖sdiSubgrad f α q c p 1 0 (piatrSeq f α q c p 1 0 x₀ x₁) n‖ ^ 2) =O[atTop]
        (fun n : ℕ ↦ (n : ℝ) ^ (E - 2 * q)) := by
  set x := piatrSeq f α q c p 1 0 x₀ x₁; set u := sdiSubgrad f α q c p 1 0 x
  set ox := fun k : ℕ ↦ VariationalAnalysis.tikhonovMin f (tikhSeq c p k)
  obtain ⟨M_x, hM_x⟩ := isBounded_iff_forall_norm_le.mp (boundedness_piatrSeq hf hconv hlsc hne hc
    zero_lt_one hα hq0 hq1 le_rfl hp1 hpq x₀ x₁)
  have hx_one : x =O[atTop] fun _ : ℕ ↦ (1 : ℝ) :=
    isBigO_one_nat_iff_bddAbove.mpr ⟨M_x, fun k ↦ hM_x (x k) ⟨k, rfl⟩⟩
  have hV_bigO : (fun n : ℕ ↦ sec3V f (fun _ ↦ α / 4) (fun j ↦ (j : ℝ) ^ q) c p 1 0 x u (n + 1))
      =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ E := by
    obtain ⟨C, _, hC⟩ := hE_bd.exists_pos; refine Asymptotics.isBigO_iff.mpr ⟨C, ?_⟩
    filter_upwards [eventually_ge_atTop 1, hV_bd, hC.bound] with n _ hVn hbd
    rw [Real.norm_of_nonneg (sec3V_nonneg _ _ _ _ _ _ _ _ _ _)]
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)] at hbd ⊢
    exact hVn.trans ((le_abs_self _).trans hbd)
  have hcomb_E : (fun n : ℕ ↦ (α / 4) • (x n - ox n) +
      (n : ℝ) ^ q • (alphaSeq α q n • (x n - x (n - 1)) - tikhSeq c p n • x n)) =O[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (E / 2) :=
    (isBigO_norm_sq_rpow_iff E).mp (hV_bigO.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ by
      have hsdi := piatrSeq_eq_sdi f α q c p zero_lt_one 0 x₀ x₁ (k := n + 1) (by omega)
      rw [Nat.add_one_sub_one, show n + 1 - 2 = n - 1 by omega, stepSeq_one_zero] at hsdi
      dsimp only [ox]; rw [sec3V_def, Nat.add_one_sub_one, stepSeq_one_zero, one_smul]
      congr 2; dsimp only [x, u]; rw [show piatrSeq f α q c p 1 0 x₀ x₁ (n + 1) -
        piatrSeq f α q c p 1 0 x₀ x₁ n +
        sdiSubgrad f α q c p 1 0 (piatrSeq f α q c p 1 0 x₀ x₁) (n + 1) =
        alphaSeq α q n • (piatrSeq f α q c p 1 0 x₀ x₁ n - piatrSeq f α q c p 1 0 x₀ x₁ (n - 1)) -
        tikhSeq c p n • piatrSeq f α q c p 1 0 x₀ x₁ n by rw [hsdi]; module]) EventuallyEq.rfl)
  have hq_term : (fun n : ℕ ↦ (n : ℝ) ^ q • (alphaSeq α q n • (x n - x (n - 1)) -
      tikhSeq c p n • x n)) =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ (E / 2) :=
    (hcomb_E.sub (((hxox.trans (isBigO_natCast_rpow_of_le hF)).const_smul_left (α / 4)))).congr_left
      fun n ↦ by dsimp only [Pi.sub_apply, Pi.smul_apply, x, ox]; module
  have hmul_inv : (fun n : ℕ ↦ alphaSeq α q n • (x n - x (n - 1)) - tikhSeq c p n • x n) =O[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (E / 2 - q) := by
    refine ((Asymptotics.isBigO_refl (fun n : ℕ ↦ (n : ℝ) ^ (-q)) atTop).smul hq_term).congr'
      ((eventually_ge_atTop 1).mono fun n hn ↦ ?_) ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
    · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      dsimp only; rw [smul_smul, Real.rpow_neg hn_pos.le,
        inv_mul_cancel₀ (natCast_rpow_ne_zero hn q), one_smul]
    · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      dsimp only; rw [smul_eq_mul, ← Real.rpow_add hn_pos, show -q + E / 2 = E / 2 - q by ring]
  have hα_dx : (fun n : ℕ ↦ alphaSeq α q n • (x n - x (n - 1))) =O[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (E / 2 - q) :=
    (hmul_inv.add ((((tikhSeq_isBigO c p).trans (isBigO_natCast_rpow_of_le hpE)).smul
      hx_one).congr_right fun _ ↦ mul_one _)).congr_left fun n ↦ by module
  have hdx : (fun n : ℕ ↦ x n - x (n - 1)) =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ (E / 2 - q) := by
    obtain ⟨C, _, hC⟩ := hα_dx.exists_pos; refine Asymptotics.isBigO_iff.mpr ⟨2 * C, ?_⟩
    filter_upwards [eventually_ge_atTop 1, hC.bound,
      (tendsto_alphaSeq_one α hq0).eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))]
      with n hn hbd hα_ge
    rw [norm_smul, Real.norm_of_nonneg (by linarith : 0 ≤ alphaSeq α q n),
      Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)] at hbd
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)]
    linarith [(mul_le_mul_of_nonneg_right hα_ge.le (norm_nonneg (x n - x (n - 1)))).trans hbd]
  have hdx_sq : (fun n : ℕ ↦ ‖x n - x (n - 1)‖ ^ 2) =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ (E - 2 * q) :=
    (isBigO_norm_sq_rpow_iff (E - 2 * q)).mpr (hdx.congr' EventuallyEq.rfl
      (Eventually.of_forall fun n ↦ congrArg ((n : ℝ) ^ ·) (by ring)))
  have hu : u =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ (E / 2 - q) := by
    have hdx_sub : (fun n : ℕ ↦ x (n - 1) - x (n - 2)) =O[atTop]
        fun n : ℕ ↦ (n : ℝ) ^ (E / 2 - q) :=
      (isBigO_rpow_comp_sub hdx 1).congr' ((eventually_ge_atTop 2).mono fun n hn ↦ by
        dsimp only; rw [show n - 1 - 1 = n - 2 by omega]) EventuallyEq.rfl
    have h1 := (((alphaSeq_isBigO_one α hq0).comp_tendsto (tendsto_sub_atTop_nat 1)).smul
      hdx_sub).congr_right fun _ ↦ one_mul _
    have h2 := (((isBigO_rpow_comp_sub (tikhSeq_isBigO c p) 1).trans
      (isBigO_natCast_rpow_of_le hpE)).smul (hx_one.comp_tendsto (tendsto_sub_atTop_nat
        1))).congr_right fun _ ↦ mul_one _
    exact ((h1.sub hdx).sub h2).congr_left fun n ↦ by
      dsimp only [u, Function.comp_apply]
      rw [sdiSubgrad_def, stepSeq_one_zero, inv_one, one_smul]; module
  exact ⟨hdx_sq, (isBigO_norm_sq_rpow_iff (E - 2 * q)).mpr (hu.congr' EventuallyEq.rfl
    (Eventually.of_forall fun n ↦ congrArg ((n : ℝ) ^ ·) (by ring)))⟩

private lemma obj_gap_isBigO {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {f : H → EReal} (hf : VariationalAnalysis.IsProperPotential f)
    (hconv : Convex ℝ {p : H × ℝ | f p.1 ≤ p.2}) (hlsc : LowerSemicontinuous f)
    {xStar : H} (hxStar : IsMinOn f Set.univ xStar) {α q c p : ℝ} (hc : 0 < c) (x₀ x₁ : H)
    {G M : ℝ} (hGM : G ≤ M) (hpM : -p ≤ M)
    (hgap : (fun n : ℕ ↦ (VariationalAnalysis.tikhonovFunc f (tikhSeq c p n)
        (piatrSeq f α q c p 1 0 x₀ x₁ n)).toReal -
      (VariationalAnalysis.tikhonovFunc f (tikhSeq c p n)
        (VariationalAnalysis.tikhonovMin f (tikhSeq c p n))).toReal) =O[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ G) :
    (fun n : ℕ ↦ (f (piatrSeq f α q c p 1 0 x₀ x₁ n)).toReal - (⨅ z : H, f z).toReal) =O[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ M := by
  obtain ⟨hiInf, _, htopStar⟩ := iInf_eq_of_isMinOn hf hxStar; rw [hiInf]
  have h1 := hgap.trans (isBigO_natCast_rpow_of_le hGM)
  have h2 : (fun n : ℕ ↦ (tikhSeq c p n / 2) * ‖xStar‖ ^ 2) =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ M :=
    ((((tikhSeq_isBigO c p).const_mul_left (1 / 2)).const_mul_left (‖xStar‖ ^ 2)).congr_left
      fun n ↦ by ring).trans (isBigO_natCast_rpow_of_le hpM)
  obtain ⟨C, hC⟩ := (h1.add h2).bound; refine Asymptotics.isBigO_iff.mpr ⟨C, ?_⟩
  filter_upwards [eventually_ge_atTop 2, hC] with n hn hbd
  have ⟨hx_top, hx_nn⟩ := piatrSeq_apply_ne_top hf hconv hlsc hxStar α q c p zero_lt_one 0 x₀ x₁ hn
  have hle := toReal_sub_toReal_le_tikhonovFunc_sub hf hconv hlsc hc p (by omega : 1 ≤ n)
    hx_top htopStar
  rw [Real.norm_of_nonneg hx_nn]; exact hle.trans (by
    simpa only [Real.norm_of_nonneg (hx_nn.trans hle)] using hbd)

end UnitStepEnergy

/-! ### 4. Main Theorem: Strong Convergence for Constant Unit Stepsize -/

section MainTheorem

/-- Full strong convergence of the (PIATR) sequence with constant unit stepsize
($\lambda_k \equiv 1$, $\delta = 0$) to the unique minimal-norm global minimizer $x^*$ of $f$ in
the subcritical regime $0 < q < 1$, $1 < p < q + 1$, with convergence rates across all three
parameter subregimes and weighted summability when $2q < p < q + 1$. -/
theorem strong_convergence_unit_step
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {f : H → EReal} (hf_prop : VariationalAnalysis.IsProperPotential f)
    (hf_conv : Convex ℝ {p : H × ℝ | f p.1 ≤ p.2}) (hf_lsc : LowerSemicontinuous f)
    (hne : {x : H | IsMinOn f Set.univ x}.Nonempty)
    {α q c p : ℝ} (hα : 0 < α) (hq0 : 0 < q) (hq1 : q < 1) (hc : 0 < c)
    (hp1 : 1 < p) (hpq : p < q + 1) (x₀ x₁ : H) :
    let x := piatrSeq f α q c p 1 0 x₀ x₁
    let u := sdiSubgrad f α q c p 1 0 x
    let ox := fun k : ℕ ↦ VariationalAnalysis.tikhonovMin f (tikhSeq c p k)
    let fT := fun k : ℕ ↦ VariationalAnalysis.tikhonovFunc f (tikhSeq c p k)
    ∃ xStar : H, IsMinOn f Set.univ xStar ∧ (∀ y : H, IsMinOn f Set.univ y → ‖xStar‖ ≤ ‖y‖) ∧
      (p ≤ 2 * q →
        (fun n : ℕ ↦ x n - ox n) =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ ((q - 1) / 2)) ∧
        Tendsto x atTop (𝓝 xStar) ∧
        (fun n : ℕ ↦ ‖x n - x (n - 1)‖ ^ 2) =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (q - p - 1)) ∧
        (fun n : ℕ ↦ ‖u n‖ ^ 2) =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (q - p - 1)) ∧
        (fun n : ℕ ↦ (f (x n)).toReal - (⨅ z : H, f z).toReal) =O[atTop]
          (fun n : ℕ ↦ (n : ℝ) ^ (-p))) ∧
      (2 * q < p → p ≤ (3 * q + 1) / 2 →
        (fun n : ℕ ↦ x n - ox n) =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ ((q - 1) / 2)) ∧
        Tendsto x atTop (𝓝 xStar) ∧
        (fun n : ℕ ↦ (fT n (x n)).toReal - (fT n (ox n)).toReal) =O[atTop]
          (fun n : ℕ ↦ (n : ℝ) ^ (-q - 1)) ∧
        (fun n : ℕ ↦ ‖x n - x (n - 1)‖ ^ 2) =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (-q - 1)) ∧
        (fun n : ℕ ↦ ‖u n‖ ^ 2) =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (-q - 1)) ∧
        (fun n : ℕ ↦ (f (x n)).toReal - (⨅ z : H, f z).toReal) =O[atTop]
          (fun n : ℕ ↦ (n : ℝ) ^ (-p)) ∧
        Summable (fun k : ℕ ↦ (k : ℝ) ^ q * ((fT k (x k)).toReal - (fT k (ox k)).toReal)) ∧
        Summable (fun k : ℕ ↦ (k : ℝ) ^ (2 * q) * ‖u k‖ ^ 2) ∧
        Summable (fun k : ℕ ↦ (k : ℝ) ^ q * ‖x (k + 1) - x k‖ ^ 2)) ∧
      ((3 * q + 1) / 2 < p →
        (fun n : ℕ ↦ x n - ox n) =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (p - q - 1)) ∧
        Tendsto x atTop (𝓝 xStar) ∧
        (fun n : ℕ ↦ (fT n (x n)).toReal - (fT n (ox n)).toReal) =O[atTop]
          (fun n : ℕ ↦ (n : ℝ) ^ (2 * p - 4 * q - 2)) ∧
        (fun n : ℕ ↦ ‖x n - x (n - 1)‖ ^ 2) =O[atTop]
          (fun n : ℕ ↦ (n : ℝ) ^ (2 * p - 4 * q - 2)) ∧
        (fun n : ℕ ↦ ‖u n‖ ^ 2) =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (2 * p - 4 * q - 2)) ∧
        (p < (4 * q + 2) / 3 →
          (fun n : ℕ ↦ (f (x n)).toReal - (⨅ z : H, f z).toReal) =O[atTop]
            (fun n : ℕ ↦ (n : ℝ) ^ (-p))) ∧
        ((4 * q + 2) / 3 ≤ p →
          (fun n : ℕ ↦ (f (x n)).toReal - (⨅ z : H, f z).toReal) =O[atTop]
            (fun n : ℕ ↦ (n : ℝ) ^ (2 * p - 4 * q - 2))) ∧
        Summable (fun k : ℕ ↦ (k : ℝ) ^ q * ((fT k (x k)).toReal - (fT k (ox k)).toReal)) ∧
        Summable (fun k : ℕ ↦ (k : ℝ) ^ (2 * q) * ‖u k‖ ^ 2) ∧
        Summable (fun k : ℕ ↦ (k : ℝ) ^ q * ‖x (k + 1) - x k‖ ^ 2)) := by
  intro x u ox fT
  obtain ⟨xStar, ⟨hxStar_min, hxStar_norm⟩, _⟩ :=
    VariationalAnalysis.existsUnique_minNorm_isMinOn_ereal hf_conv hf_lsc hne
  obtain ⟨K₀, _, c_nu, hc_nu, hcoeff, C_e, hCe, he_dec⟩ :=
    sec3E_unit_decay hf_prop hf_conv hf_lsc hxStar_min hα hq0 hq1 hc hp1 hpq x₀ x₁
  have hox_lim := tendsto_tikhonovMin_tikhSeq hf_prop hf_conv hf_lsc hc (p := p) (by linarith)
    hxStar_min hxStar_norm
  have hcomp_of : ∀ {n : ℕ}, K₀ ≤ n → 2 ≤ n → 0 ≤ sec3E f α q c p x₀ x₁ (n + 1) ∧
      (n : ℝ) ^ (2 * q) * ((fT n (x n)).toReal - (fT n (ox n)).toReal) ≤
        sec3E f α q c p x₀ x₁ (n + 1) ∧
      sec3V f (fun _ ↦ α / 4) (fun j ↦ (j : ℝ) ^ q) c p 1 0 x u (n + 1) ≤
        sec3E f α q c p x₀ x₁ (n + 1) ∧
      c_nu * ‖x n - ox n‖ ^ 2 ≤ sec3E f α q c p x₀ x₁ (n + 1) := fun hn hn2 ↦ by
    have hmu := (hcoeff _ hn).1; have hnu := (hcoeff _ hn).2
    have hgap := tikhonovFunc_gap_nonneg hf_prop hf_conv hf_lsc hxStar_min α q hc p zero_lt_one 0
      x₀ x₁ hn2
    have hc4 := sec3E_component_le hf_prop hf_conv hf_lsc hxStar_min hc x₀ x₁ hn2
      ((Real.rpow_nonneg (Nat.cast_nonneg _) _).trans hmu) (hc_nu.le.trans hnu)
    exact ⟨hc4.1, (mul_le_mul_of_nonneg_right hmu hgap).trans hc4.2.1, hc4.2.2.1,
      (mul_le_mul_of_nonneg_right hnu (sq_nonneg _)).trans hc4.2.2.2⟩
  have hE_to_fT : ∀ E : ℝ, (fun n : ℕ ↦ sec3E f α q c p x₀ x₁ (n + 1)) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ E) →
      (fun n : ℕ ↦ (fT n (x n)).toReal - (fT n (ox n)).toReal) =O[atTop]
        (fun n : ℕ ↦ (n : ℝ) ^ (E - 2 * q)) := fun E hE ↦ by
    obtain ⟨C, _, hC⟩ := hE.exists_pos; refine Asymptotics.isBigO_iff.mpr ⟨C, ?_⟩
    filter_upwards [eventually_ge_atTop (max K₀ 2), hC.bound] with n hn hbd
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hgap := tikhonovFunc_gap_nonneg hf_prop hf_conv hf_lsc hxStar_min α q hc p zero_lt_one 0
      x₀ x₁ ((le_max_right K₀ 2).trans hn)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hn_pos.le _)] at hbd
    have hdiv := div_le_div_of_nonneg_right ((hcomp_of ((le_max_left K₀ 2).trans hn)
      ((le_max_right K₀ 2).trans hn)).2.1.trans ((le_abs_self _).trans hbd))
      (Real.rpow_pos_of_pos hn_pos (2 * q)).le
    rw [mul_comm ((n : ℝ) ^ (2 * q)), mul_div_cancel_right₀ _
      (Real.rpow_pos_of_pos hn_pos (2 * q)).ne'] at hdiv
    rw [Real.norm_of_nonneg hgap, Real.norm_of_nonneg (Real.rpow_nonneg hn_pos.le _),
      show E - 2 * q = E + -(2 * q) by ring, Real.rpow_add hn_pos, Real.rpow_neg hn_pos.le]
    simpa only [div_eq_mul_inv, mul_assoc] using hdiv
  have hE_to_xox : ∀ E : ℝ, (fun n : ℕ ↦ sec3E f α q c p x₀ x₁ (n + 1)) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ E) →
      (fun n : ℕ ↦ x n - ox n) =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (E / 2)) := fun E hE ↦ by
    obtain ⟨C, _, hC⟩ := hE.exists_pos
    refine (isBigO_norm_sq_rpow_iff E).mp (Asymptotics.isBigO_iff.mpr ⟨C / c_nu, ?_⟩)
    filter_upwards [eventually_ge_atTop (max K₀ 2), hC.bound] with n hn hbd
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hn_pos.le _)] at hbd
    rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (Real.rpow_nonneg hn_pos.le _)]
    exact ((le_div_iff₀' hc_nu).mpr ((hcomp_of ((le_max_left K₀ 2).trans hn)
      ((le_max_right K₀ 2).trans hn)).2.2.2.trans ((le_abs_self _).trans hbd))).trans_eq
      (by ring)
  have hV_sub_e : ∀ᶠ n : ℕ in atTop,
      sec3V f (fun _ ↦ α / 4) (fun j ↦ (j : ℝ) ^ q) c p 1 0 x u (n + 1) ≤
        sec3E f α q c p x₀ x₁ (n + 1) := (eventually_ge_atTop (max K₀ 2)).mono fun _ hn ↦
    (hcomp_of ((le_max_left K₀ 2).trans hn) ((le_max_right K₀ 2).trans hn)).2.2.1
  have hE_of : ∀ E : ℝ, q - p ≤ E → 2 * q - p - 1 + max q (p - q) ≤ E →
      max (p - q - 2 + max q (p - q)) (q - 2 + max q (p - q)) ≤ E →
      (fun n : ℕ ↦ sec3E f α q c p x₀ x₁ (n + 1)) =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ E :=
    fun E h1 h2 h3 ↦ Asymptotics.isBigO_iff.mpr ⟨3 * C_e,
      ((eventually_ge_atTop (max K₀ 2)).and he_dec).mono fun n ⟨hn, hbd⟩ ↦ by
        have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr (by omega)
        rw [Real.norm_of_nonneg (hcomp_of ((le_max_left K₀ 2).trans hn)
          ((le_max_right K₀ 2).trans hn)).1,
          Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)]
        nlinarith [Real.rpow_le_rpow_of_exponent_le hn1 h1,
          Real.rpow_le_rpow_of_exponent_le hn1 h2, Real.rpow_le_rpow_of_exponent_le hn1 h3]⟩
  have hlim_of : ∀ {F : ℝ}, F < 0 → (fun n : ℕ ↦ x n - ox n) =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ F) →
      Tendsto x atTop (𝓝 xStar) := fun hF hO ↦ by
    simpa only [zero_add] using ((tendsto_zero_of_isBigO_rpow hO hF).add hox_lim).congr
      fun _ ↦ sub_add_cancel _ _
  refine ⟨xStar, hxStar_min, hxStar_norm, fun hp2q ↦ ?_, fun h2qp hp3q ↦ ?_, fun h3qp ↦ ?_⟩
  · have hmax_eq : max q (p - q) = q := max_eq_left (by linarith)
    have hE := hE_of (3 * q - p - 1) (by linarith) (by rw [hmax_eq]; linarith)
      (by rw [hmax_eq]; exact max_le (by linarith) (by linarith))
    have hfT := hE_to_fT (3 * q - p - 1) hE
    rw [show 3 * q - p - 1 - 2 * q = q - p - 1 by ring] at hfT
    have hxox_sq : (fun n : ℕ ↦ ‖x n - ox n‖ ^ 2) =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ (q - 1) := by
      obtain ⟨C, _, hC⟩ := hfT.exists_pos; refine Asymptotics.isBigO_iff.mpr ⟨2 * C / c, ?_⟩
      filter_upwards [eventually_ge_atTop 2, hC.bound] with n hn hbd
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      have hquad := tikhonovFunc_tikhSeq_add_sq_le hf_prop hf_conv hf_lsc hc p (by omega : 1 ≤ n)
        (piatrSeq_apply_ne_top hf_prop hf_conv hf_lsc hxStar_min α q c p zero_lt_one 0 x₀ x₁ hn).1
      have hgap := tikhonovFunc_gap_nonneg hf_prop hf_conv hf_lsc hxStar_min α q hc p zero_lt_one 0
        x₀ x₁ hn
      rw [Real.norm_of_nonneg hgap, Real.norm_of_nonneg (Real.rpow_nonneg hn_pos.le _)] at hbd
      have h1 : (tikhSeq c p n / 2) * ‖x n - ox n‖ ^ 2 ≤ C * (n : ℝ) ^ (q - p - 1) := by linarith
      rw [tikhSeq_def] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * (n : ℝ) ^ p / c)
      rw [show (2 * (n : ℝ) ^ p / c) * (c / (n : ℝ) ^ p / 2 * ‖x n - ox n‖ ^ 2) = ‖x n - ox n‖ ^ 2
          by field_simp [hc.ne', (natCast_rpow_ne_zero (by omega : 1 ≤ n) p)],
        show (2 * (n : ℝ) ^ p / c) * (C * (n : ℝ) ^ (q - p - 1)) = (2 * C / c) * ((n : ℝ) ^ p *
          (n : ℝ) ^ (q - p - 1)) by ring, ← Real.rpow_add hn_pos,
        show p + (q - p - 1) = q - 1 by ring] at h2
      rwa [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (Real.rpow_nonneg hn_pos.le _)]
    have hxox := (isBigO_norm_sq_rpow_iff (q - 1)).mp hxox_sq
    have hvel := vel_sq_and_subgrad_sq_isBigO hf_prop hf_conv hf_lsc hne hα hq0 hq1 hc hp1 hpq
      x₀ x₁ (E := 3 * q - p - 1) (F := (q - 1) / 2) (by linarith) (by linarith) hV_sub_e hxox hE
    rw [show 3 * q - p - 1 - 2 * q = q - p - 1 by ring] at hvel
    exact ⟨hxox, hlim_of (by linarith) hxox, hvel.1, hvel.2,
      obj_gap_isBigO hf_prop hf_conv hf_lsc hxStar_min hc x₀ x₁ (G := q - p - 1) (M := -p)
        (by linarith) le_rfl hfT⟩
  · have hmax_eq : max q (p - q) = p - q := max_eq_right (by linarith)
    have hE := hE_of (q - 1) (by linarith) (by rw [hmax_eq]; linarith)
      (by rw [hmax_eq]; exact max_le (by linarith) (by linarith))
    have hxox := hE_to_xox (q - 1) hE; have hfT := hE_to_fT (q - 1) hE
    rw [show q - 1 - 2 * q = -q - 1 by ring] at hfT
    have hvel := vel_sq_and_subgrad_sq_isBigO hf_prop hf_conv hf_lsc hne hα hq0 hq1 hc hp1 hpq
      x₀ x₁ (E := q - 1) (F := (q - 1) / 2) le_rfl (by linarith) hV_sub_e hxox hE
    rw [show q - 1 - 2 * q = -q - 1 by ring] at hvel
    have hsum := sec3E_unit_summable hf_prop hf_conv hf_lsc hxStar_min hα hq0 hq1 hc hp1 hpq h2qp
      x₀ x₁
    exact ⟨hxox, hlim_of (by linarith) hxox, hfT, hvel.1, hvel.2, obj_gap_isBigO hf_prop hf_conv
      hf_lsc hxStar_min hc x₀ x₁ (G := -q - 1) (M := -p) (by linarith) le_rfl hfT, hsum.1,
      hsum.2.1, hsum.2.2⟩
  · have hmax_eq : max q (p - q) = p - q := max_eq_right (by linarith)
    have hE := hE_of (2 * p - 2 * q - 2) (by linarith) (by rw [hmax_eq]; linarith)
      (by rw [hmax_eq]; exact max_le (by linarith) (by linarith))
    have hxox := (hE_to_xox (2 * p - 2 * q - 2) hE).congr' EventuallyEq.rfl
      (Eventually.of_forall fun n ↦ congrArg ((n : ℝ) ^ ·) (by ring :
        (2 * p - 2 * q - 2) / 2 = p - q - 1))
    have hfT := hE_to_fT (2 * p - 2 * q - 2) hE
    rw [show 2 * p - 2 * q - 2 - 2 * q = 2 * p - 4 * q - 2 by ring] at hfT
    have hvel := vel_sq_and_subgrad_sq_isBigO hf_prop hf_conv hf_lsc hne hα hq0 hq1 hc hp1 hpq
      x₀ x₁ (E := 2 * p - 2 * q - 2) (F := p - q - 1) (by linarith) (by linarith) hV_sub_e hxox hE
    rw [show 2 * p - 2 * q - 2 - 2 * q = 2 * p - 4 * q - 2 by ring] at hvel
    have hsum := sec3E_unit_summable hf_prop hf_conv hf_lsc hxStar_min hα hq0 hq1 hc hp1 hpq
      (by linarith) x₀ x₁
    exact ⟨hxox, hlim_of (by linarith) hxox, hfT, hvel.1, hvel.2,
      fun _ ↦ obj_gap_isBigO hf_prop hf_conv hf_lsc hxStar_min hc x₀ x₁ (G := 2 * p - 4 * q - 2)
        (M := -p) (by linarith) le_rfl hfT,
      fun _ ↦ obj_gap_isBigO hf_prop hf_conv hf_lsc hxStar_min hc x₀ x₁ (G := 2 * p - 4 * q - 2)
        (M := 2 * p - 4 * q - 2) le_rfl (by linarith) hfT, hsum.1, hsum.2.1, hsum.2.2⟩

end MainTheorem

end Papers.arxiv_2302_02115

end
